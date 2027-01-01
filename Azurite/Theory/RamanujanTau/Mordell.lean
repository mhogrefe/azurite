/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.RamanujanTau.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Mordell's theorem: `τ` is multiplicative

For a prime `p` and a function `f` on `ℍ` that is invariant of weight 12 under `SL(2, ℤ)`, the
**Hecke operator**

  `(T_p f)(z) = p ^ 11 f(p z) + p⁻¹ ∑_{j < p} f((z + j) / p)`

is again invariant (`heckeFun_slash`): `T` permutes the points `(z + j) / p` cyclically, and `S`
swaps `p z` with `z / p` and permutes the others by `j ↦ j'` with `j j' ≡ -1 (mod p)`.  On
q-expansions, `T_p` sends `∑ a(n) q ^ n` to `∑ (a(p n) + p ^ 11 a(n / p)) q ^ n` (the second term
only for `p ∣ n`).  So `T_p Δ` is a cusp form of weight 12, hence `c Δ` (`dim S₁₂ = 1`), and
`c = τ(p)` from the coefficient of `q`.  Comparing coefficients:

* **`ramanujanTau_hecke`**: `τ(p n) + p ^ 11 τ(n / p) [p ∣ n] = τ(p) τ(n)`;
* **`ramanujanTau_mul`**: `τ(m n) = τ(m) τ(n)` for coprime `m`, `n`;
* **`ramanujanTau_prime_pow_succ_succ`**: `τ(p ^ (e + 2)) = τ(p) τ(p ^ (e + 1)) - p ^ 11 τ(p ^ e)`.
-/

namespace Azurite.RamanujanTau

open UpperHalfPlane ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

noncomputable section

section Points

variable (p : ℕ) [hp : NeZero p]

/-- `p z` as a point of `ℍ`. -/
def mulPt (z : ℍ) : ℍ :=
  ⟨p * (z : ℂ), by simpa using mul_pos (Nat.cast_pos.2 (Nat.pos_of_neZero p)) z.im_pos⟩

/-- `(z + j) / p` as a point of `ℍ`. -/
def shPt (j : ℕ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + j) / p, by
    simpa [Complex.div_natCast_im] using div_pos z.im_pos (Nat.cast_pos.2 (Nat.pos_of_neZero p))⟩

@[simp] theorem coe_mulPt (z : ℍ) : (mulPt p z : ℂ) = p * z := rfl

@[simp] theorem coe_shPt (j : ℕ) (z : ℍ) : (shPt p j z : ℂ) = (z + j) / p := rfl

end Points

section Invariance

variable {f : ℍ → ℂ}

/-- A weight-12 invariant `f` satisfies `f(w') = (c w + d) ^ 12 f(w)` when `w' = (a w + b) /
(c w + d)` with `a d - b c = 1`. -/
theorem eq_of_moebius (hf : ∀ g : SL(2, ℤ), f ∣[(12 : ℤ)] g = f) (a b c d : ℤ)
    (hdet : a * d - b * c = 1) (w w' : ℍ) (h : (w' : ℂ) = (a * w + b) / (c * w + d)) :
    f w' = (c * (w : ℂ) + d) ^ 12 * f w := by
  let g : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two]; linarith⟩
  have hw : w' = g • w := by
    ext
    rw [coe_specialLinearGroup_apply, h]
    simp [g]
  have hden : denom g w = c * (w : ℂ) + d := by
    change ((Int.castRingHom ℝ c : ℝ) : ℂ) * w + ((Int.castRingHom ℝ d : ℝ) : ℂ) = _
    simp
  have h1 := congrFun (hf g) w
  rw [SL_slash_apply, hden, ← hw] at h1
  have hne : c * (w : ℂ) + d ≠ 0 := hden ▸ denom_ne_zero g w
  rw [← h1, mul_left_comm, ← zpow_natCast, ← zpow_add₀ hne]
  simp

/-- A weight-12 invariant `f` is 1-periodic: `f(w') = f(w)` when `w' = w + n`. -/
theorem eq_of_add_int (hf : ∀ g : SL(2, ℤ), f ∣[(12 : ℤ)] g = f) (n : ℤ) (w w' : ℍ)
    (h : (w' : ℂ) = w + n) : f w' = f w := by
  simpa using eq_of_moebius hf 1 n 0 1 (by ring) w w' (by simp [h])

end Invariance

section Hecke

variable (p : ℕ) [NeZero p] (f : ℍ → ℂ)

/-- The **Hecke operator** `T_p` in weight 12:
`(T_p f)(z) = p ^ 11 f(p z) + p⁻¹ ∑_{j < p} f((z + j) / p)`. -/
def heckeFun (z : ℍ) : ℂ :=
  (p : ℂ) ^ 11 * f (mulPt p z) + (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (shPt p j z)

variable {p f}

theorem coe_T_smul (z : ℍ) : ((T • z : ℍ) : ℂ) = z + 1 := by
  rw [modular_T_smul, coe_vadd]
  push_cast
  ring

theorem coe_S_smul (z : ℍ) : ((S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [modular_S_smul]
  simp [inv_neg]

/-- `T_p f` is 1-periodic. -/
theorem heckeFun_T (hf : ∀ g : SL(2, ℤ), f ∣[(12 : ℤ)] g = f) (z : ℍ) :
    heckeFun p f (T • z) = heckeFun p f z := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have h1 : f (mulPt p (T • z)) = f (mulPt p z) :=
    eq_of_add_int hf p _ _ (by simp only [coe_mulPt, coe_T_smul]; push_cast; ring)
  have h2 : ∀ j, shPt p j (T • z) = shPt p (j + 1) z := fun j => by
    ext
    simp only [coe_shPt, coe_T_smul]
    push_cast
    ring
  have h3 : f (shPt p p z) = f (shPt p 0 z) :=
    eq_of_add_int hf 1 _ _ (by simp; field_simp)
  have hsum : ∑ j ∈ Finset.range p, f (shPt p (j + 1) z) =
      ∑ j ∈ Finset.range p, f (shPt p j z) := by
    have a := Finset.sum_range_succ' (fun j => f (shPt p j z)) p
    have b := Finset.sum_range_succ (fun j => f (shPt p j z)) p
    rw [h3] at b
    linear_combination b - a
  simp only [heckeFun, h1, h2, hsum]

/-- `-j⁻¹ mod p` in `[0, p)`. -/
def negInvMod (p : ℕ) (j : ℕ) : ℕ := (-((j : ZMod p)⁻¹)).val

section Prime

variable [hp : Fact p.Prime]

theorem negInvMod_mem {j : ℕ} (hj : j ∈ Finset.Ico 1 p) : negInvMod p j ∈ Finset.Ico 1 p := by
  rw [Finset.mem_Ico] at hj ⊢
  have hj0 : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
  refine ⟨Nat.one_le_iff_ne_zero.2 ?_, ZMod.val_lt _⟩
  rw [negInvMod, Ne, ZMod.val_eq_zero, neg_eq_zero]
  exact inv_ne_zero hj0

theorem natCast_negInvMod (j : ℕ) : (negInvMod p j : ZMod p) = -((j : ZMod p)⁻¹) :=
  ZMod.natCast_zmod_val _

theorem negInvMod_negInvMod {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    negInvMod p (negInvMod p j) = j := by
  rw [Finset.mem_Ico] at hj
  have hj0 : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
  rw [negInvMod, natCast_negInvMod, inv_neg, inv_inv, neg_neg, ZMod.val_natCast_of_lt hj.2]

theorem dvd_mul_negInvMod_add_one {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    p ∣ j * negInvMod p j + 1 := by
  rw [Finset.mem_Ico] at hj
  have hj0 : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [natCast_negInvMod, mul_neg, mul_inv_cancel₀ hj0, neg_add_cancel]

/-- `T_p f` has weight 12 under `S`. -/
theorem heckeFun_S (hf : ∀ g : SL(2, ℤ), f ∣[(12 : ℤ)] g = f) (z : ℍ) :
    heckeFun p f (S • z) = (z : ℂ) ^ 12 * heckeFun p f z := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h1 : f (mulPt p (S • z)) = ((z : ℂ) / p) ^ 12 * f (shPt p 0 z) := by
    have := eq_of_moebius hf 0 (-1) 1 0 (by ring) (shPt p 0 z) (mulPt p (S • z))
      (by
        simp only [coe_shPt, coe_mulPt, coe_S_smul]
        push_cast
        simp only [zero_mul, add_zero, zero_add, one_mul]
        field_simp)
    simpa using this
  have h2 : f (shPt p 0 (S • z)) = ((p : ℂ) * z) ^ 12 * f (mulPt p z) := by
    have := eq_of_moebius hf 0 (-1) 1 0 (by ring) (mulPt p z) (shPt p 0 (S • z))
      (by
        simp only [coe_shPt, coe_mulPt, coe_S_smul]
        push_cast
        simp only [zero_mul, add_zero, zero_add, one_mul]
        field_simp)
    simpa using this
  have h3 : ∀ j ∈ Finset.Ico 1 p,
      f (shPt p j (S • z)) = (z : ℂ) ^ 12 * f (shPt p (negInvMod p j) z) := by
    intro j hj
    obtain ⟨k, hk⟩ := dvd_mul_negInvMod_add_one hj
    have hkC : (p : ℂ) * k = j * negInvMod p j + 1 := by exact_mod_cast hk.symm
    have hkZ : (j : ℤ) * negInvMod p j + 1 = p * k := by exact_mod_cast hk
    have := eq_of_moebius hf j (-k) p (-(negInvMod p j)) (by linear_combination -hkZ)
      (shPt p (negInvMod p j) z) (shPt p j (S • z)) (by
        simp only [coe_shPt, coe_S_smul]
        push_cast
        have hd : (p : ℂ) * (((z : ℂ) + negInvMod p j) / p) + -(negInvMod p j : ℂ) = z := by
          field_simp
          ring
        rw [hd]
        field_simp
        linear_combination hkC)
    rw [this]
    congr 1
    simp
    field_simp
    ring
  have hsplit : ∀ g : ℕ → ℂ, ∑ j ∈ Finset.range p, g j = g 0 + ∑ j ∈ Finset.Ico 1 p, g j :=
    fun g => by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_neZero p)]
  have hsum : ∑ j ∈ Finset.Ico 1 p, f (shPt p j (S • z)) =
      (z : ℂ) ^ 12 * ∑ j ∈ Finset.Ico 1 p, f (shPt p j z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_nbij' (negInvMod p) (negInvMod p) (fun j hj => negInvMod_mem hj)
      (fun j hj => negInvMod_mem hj) (fun j hj => negInvMod_negInvMod hj)
      (fun j hj => negInvMod_negInvMod hj) h3
  simp only [heckeFun, hsplit, h1, h2, hsum]
  field_simp
  ring

/-- `T_p f` is invariant of weight 12 under `SL(2, ℤ)`. -/
theorem heckeFun_slash (hf : ∀ g : SL(2, ℤ), f ∣[(12 : ℤ)] g = f) (g : SL(2, ℤ)) :
    heckeFun p f ∣[(12 : ℤ)] g = heckeFun p f := by
  refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ g
  · ext z
    rw [SL_slash_apply, heckeFun_S hf, denom_S]
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [mul_comm, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz]
    simp
  · ext z
    rw [SL_slash_apply, heckeFun_T hf, denom]
    simp

end Prime

end Hecke

section QExpansion

open Function
open scoped Real

variable {p : ℕ} [NeZero p]

theorem qParam_mulPt (z : ℍ) : Periodic.qParam 1 (mulPt p z) = Periodic.qParam 1 z ^ p := by
  simp only [Periodic.qParam, coe_mulPt, Complex.ofReal_one, div_one, ← Complex.exp_natCast_mul]
  ring_nf

/-- `∑_{j < p} q((z + j) / p) ^ m` is `p q(z) ^ (m / p)` for `p ∣ m` and `0` otherwise. -/
theorem sum_qParam_shPt_pow (z : ℍ) (m : ℕ) :
    ∑ j ∈ Finset.range p, Periodic.qParam 1 (shPt p j z) ^ m =
      if p ∣ m then (p : ℂ) * Periodic.qParam 1 z ^ (m / p) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  set r := Complex.exp (2 * π * Complex.I * z / p)
  set ζ := Complex.exp (2 * π * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have hq : ∀ j : ℕ, Periodic.qParam 1 (shPt p j z) ^ m = r ^ m * (ζ ^ m) ^ j := by
    intro j
    simp only [Periodic.qParam, coe_shPt, Complex.ofReal_one, div_one, r, ζ,
      ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    field_simp
  simp only [hq, ← Finset.mul_sum]
  split_ifs with hdvd
  · obtain ⟨n, rfl⟩ := hdvd
    have h1 : ζ ^ (p * n) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    rw [h1, Nat.mul_div_cancel_left n (Nat.pos_of_neZero p)]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm]
    congr 1
    simp only [Periodic.qParam, Complex.ofReal_one, div_one, r, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  · have h1 : ζ ^ m ≠ 1 := fun h => hdvd ((hζ.pow_eq_one_iff_dvd m).1 h)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm m, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

/-- **The q-expansion of `T_p f`**: if `f(z) = ∑ a(m) q ^ m`, then
`(T_p f)(z) = ∑ (a(p n) + p ^ 11 a(n / p) [p ∣ n]) q ^ n`. -/
theorem hasSum_heckeFun {f : ℍ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun m => a m * Periodic.qParam 1 τ ^ m) (f τ)) (τ : ℍ) :
    HasSum (fun n => (a (p * n) + (p : ℂ) ^ 11 * (if p ∣ n then a (n / p) else 0)) *
      Periodic.qParam 1 τ ^ n) (heckeFun p f τ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hpos := Nat.pos_of_neZero p
  have hinj : Injective (fun n : ℕ => p * n) := mul_right_injective₀ (NeZero.ne p)
  -- the term `p ^ 11 f(p z)`
  have h1 : HasSum (fun n => (p : ℂ) ^ 11 * (if p ∣ n then a (n / p) else 0) *
      Periodic.qParam 1 τ ^ n) ((p : ℂ) ^ 11 * f (mulPt p τ)) := by
    refine (hinj.hasSum_iff ?_).1 ?_
    · rintro n hn
      have : ¬p ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
      simp [this]
    · have := (ha (mulPt p τ)).mul_left ((p : ℂ) ^ 11)
      refine this.congr_fun fun m => ?_
      simp only [comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hpos,
        qParam_mulPt, ← pow_mul]
      ring
  -- the term `p⁻¹ ∑_j f((z + j) / p)`
  have h2 : HasSum (fun n => a (p * n) * Periodic.qParam 1 τ ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (shPt p j τ)) := by
    have hs := (hasSum_sum fun j _ => ha (shPt p j τ) :
      HasSum (fun m => ∑ j ∈ Finset.range p, a m * Periodic.qParam 1 (shPt p j τ) ^ m) _)
    have hs' := hs.mul_left (p : ℂ)⁻¹
    simp only [← Finset.mul_sum, sum_qParam_shPt_pow] at hs'
    have hsupp : ∀ m ∉ Set.range (fun n : ℕ => p * n), (fun i => (p : ℂ)⁻¹ * (a i *
        if p ∣ i then (p : ℂ) * Periodic.qParam 1 τ ^ (i / p) else 0)) m = 0 := by
      rintro m hm
      have : ¬p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
      simp [this]
    refine ((hinj.hasSum_iff hsupp).2 hs').congr_fun fun n => ?_
    simp only [comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n hpos]
    field_simp
  rw [heckeFun, add_comm]
  exact (h2.add h1).congr_fun fun n => by ring

end QExpansion

section Mordell

open Function

/-- `Δ` is invariant of weight 12 under `SL(2, ℤ)`. -/
theorem discriminant_slash (g : SL(2, ℤ)) :
    ModularForm.discriminant ∣[(12 : ℤ)] g = ModularForm.discriminant :=
  SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
    discriminant_T_invariant g

/-- `Δ(z) = ∑ τ(m) q ^ m`. -/
theorem hasSum_discriminant (τ : ℍ) :
    HasSum (fun m => (ramanujanTau m : ℂ) * Periodic.qParam 1 τ ^ m)
      (ModularForm.discriminant τ) := by
  have := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
    one_mem_strictPeriods_SL τ
  simpa [ramanujanTau_eq_coeff] using this

variable (p : ℕ) [hp : Fact p.Prime]

instance : NeZero p := ⟨hp.out.ne_zero⟩

/-- `T_p Δ` as a cusp form of weight 12. -/
def heckeDiscriminant : CuspForm 𝒮ℒ 12 where
  toFun := heckeFun p ModularForm.discriminant
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact heckeFun_slash discriminant_slash A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hΔ : DifferentiableOn ℂ (ModularForm.discriminant ∘ ofComplex) {z | 0 < z.im} :=
      UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo'
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
    have hm : DifferentiableOn ℂ (fun w : ℂ => (ModularForm.discriminant ∘ ofComplex) (p * w))
        {z | 0 < z.im} :=
      hΔ.comp (differentiableOn_const _ |>.mul differentiableOn_id) fun w (hw : 0 < w.im) => by
        change 0 < ((p : ℂ) * w).im
        simpa using mul_pos hp0 hw
    have hs : ∀ j : ℕ, DifferentiableOn ℂ
        (fun w : ℂ => (ModularForm.discriminant ∘ ofComplex) ((w + j) / p)) {z | 0 < z.im} :=
      fun j => hΔ.comp ((differentiableOn_id.add (differentiableOn_const _)).div_const _)
        fun w (hw : 0 < w.im) => by
          change 0 < (((w : ℂ) + j) / p).im
          simpa [Complex.div_natCast_im] using div_pos hw hp0
    refine ((hm.const_mul ((p : ℂ) ^ 11)).add
      ((DifferentiableOn.fun_sum (u := Finset.range p) fun j _ => hs j).const_mul
        ((p : ℂ)⁻¹))).congr ?_
    intro w (hw : 0 < w.im)
    show heckeFun p ModularForm.discriminant (ofComplex w) =
      (p : ℂ) ^ 11 * ModularForm.discriminant (ofComplex (p * w)) +
        (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, ModularForm.discriminant (ofComplex ((w + j) / p))
    rw [ofComplex_apply_of_im_pos hw, heckeFun]
    congr 2
    · rw [show (p : ℂ) * w = (mulPt p ⟨w, hw⟩ : ℂ) from rfl, ofComplex_apply]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((w + j) / p : ℂ) = (shPt p j ⟨w, hw⟩ : ℂ) from rfl, ofComplex_apply]
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [heckeFun_slash discriminant_slash]
    have := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos
      fun τ => (hasSum_heckeFun (p := p) hasSum_discriminant τ).congr_fun fun m => smul_eq_mul ..
    simpa [ramanujanTau_zero, IsZeroAtImInfty, Filter.ZeroAtFilter] using this

/-- **Hecke relation for `τ`** (Mordell): `τ(p n) + p ^ 11 τ(n / p) [p ∣ n] = τ(p) τ(n)`. -/
theorem ramanujanTau_hecke (n : ℕ) :
    ramanujanTau (p * n) + (if p ∣ n then (p : ℤ) ^ 11 * ramanujanTau (n / p) else 0) =
      ramanujanTau p * ramanujanTau n := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (heckeDiscriminant p)
  set a : ℕ → ℂ := fun m => (ramanujanTau m : ℂ)
  have hsum : ∀ τ : ℍ, HasSum (fun m => (a (p * m) + (p : ℂ) ^ 11 *
      (if p ∣ m then a (m / p) else 0)) • Periodic.qParam 1 τ ^ m)
      ((c • CuspForm.discriminant) τ) := fun τ => by
    rw [hc]
    exact (hasSum_heckeFun hasSum_discriminant τ).congr_fun fun m => smul_eq_mul ..
  have hq : qExpansion 1 ⇑(c • CuspForm.discriminant) =
      c • qExpansion 1 ModularForm.discriminant := by
    rw [FunLike.coe_smul, ← CuspForm.coe_discriminant]
    exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c _
  have key : ∀ m, a (p * m) + (p : ℂ) ^ 11 * (if p ∣ m then a (m / p) else 0) = c * a m := by
    intro m
    rw [ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hsum m, hq,
      PowerSeries.coeff_smul, ← ramanujanTau_eq_coeff, smul_eq_mul]
  have hc1 : c = a p := by
    have := key 1
    simp only [mul_one, hp.out.not_dvd_one, ↓reduceIte, mul_zero, add_zero, a,
      ramanujanTau_one, Int.cast_one] at this
    exact this.symm
  have := key n
  rw [hc1] at this
  simp only [a] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

end Mordell

section Multiplicative

variable {p : ℕ} [hp : Fact p.Prime]

/-- `τ(p n) = τ(p) τ(n)` for `p ∤ n`. -/
theorem ramanujanTau_prime_mul {n : ℕ} (h : ¬p ∣ n) :
    ramanujanTau (p * n) = ramanujanTau p * ramanujanTau n := by
  have := ramanujanTau_hecke p n
  simpa [h] using this

/-- `τ(p ^ (e + 2) N) = τ(p) τ(p ^ (e + 1) N) - p ^ 11 τ(p ^ e N)`. -/
theorem ramanujanTau_prime_pow_mul_succ_succ (e N : ℕ) :
    ramanujanTau (p ^ (e + 2) * N) =
      ramanujanTau p * ramanujanTau (p ^ (e + 1) * N) -
        (p : ℤ) ^ 11 * ramanujanTau (p ^ e * N) := by
  have hd : p ∣ p ^ (e + 1) * N := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero e)) N
  have := ramanujanTau_hecke p (p ^ (e + 1) * N)
  rw [show p * (p ^ (e + 1) * N) = p ^ (e + 2) * N by ring,
    show p ^ (e + 1) * N / p = p ^ e * N by
      rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc,
        Nat.mul_div_cancel _ hp.out.pos],
    ite_eq_left_of_eq_true _ _ (eq_true hd)] at this
  linear_combination this

/-- **`τ(p ^ (e + 2)) = τ(p) τ(p ^ (e + 1)) - p ^ 11 τ(p ^ e)`**. -/
theorem ramanujanTau_prime_pow_succ_succ (e : ℕ) :
    ramanujanTau (p ^ (e + 2)) =
      ramanujanTau p * ramanujanTau (p ^ (e + 1)) - (p : ℤ) ^ 11 * ramanujanTau (p ^ e) := by
  simpa using ramanujanTau_prime_pow_mul_succ_succ (p := p) e 1

/-- `τ(p ^ e N) = τ(p ^ e) τ(N)` for `p ∤ N`. -/
theorem ramanujanTau_prime_pow_mul {N : ℕ} (h : ¬p ∣ N) (e : ℕ) :
    ramanujanTau (p ^ e * N) = ramanujanTau (p ^ e) * ramanujanTau N := by
  induction e using Nat.twoStepInduction with
  | zero => simp [ramanujanTau_one]
  | one => simpa using ramanujanTau_prime_mul h
  | more e ih0 ih1 =>
    rw [ramanujanTau_prime_pow_mul_succ_succ, ih0, ih1, ramanujanTau_prime_pow_succ_succ]
    ring

end Multiplicative

/-- **`τ` is multiplicative** (Mordell): `τ(m n) = τ(m) τ(n)` for coprime `m`, `n`. -/
theorem ramanujanTau_mul {m n : ℕ} (h : m.Coprime n) :
    ramanujanTau (m * n) = ramanujanTau m * ramanujanTau n := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · have hn : n = 1 := by simpa using h
      simp [hn, ramanujanTau_one]
    · simp [ramanujanTau_one]
  set p := m.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨e, m', hm', hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m) (by omega) p hpp.ne_one
  have hpm : p ∣ m := Nat.minFac_dvd m
  have he : e ≠ 0 := by
    rintro rfl
    exact hm' (by simpa [hmeq] using hpm)
  have hm'0 : m' ≠ 0 := by rintro rfl; simp [hmeq] at hm
  have hlt : m' < m := by
    have : 1 < p ^ e := Nat.one_lt_pow he hpp.one_lt
    rw [hmeq]
    nlinarith [Nat.pos_of_ne_zero hm'0]
  have hcop : m'.Coprime n := Nat.Coprime.coprime_dvd_left (hmeq ▸ dvd_mul_left m' _) h
  have hpn : ¬p ∣ n := fun hd => hpp.one_lt.ne' (Nat.dvd_one.1 (h ▸ Nat.dvd_gcd hpm hd))
  have hpmn : ¬p ∣ m' * n := fun hd => (hpp.dvd_mul.1 hd).elim hm' hpn
  rw [hmeq, mul_assoc, ramanujanTau_prime_pow_mul hpmn, ih m' (hmeq ▸ hlt) hcop,
    ramanujanTau_prime_pow_mul hm']
  ring

end

end Azurite.RamanujanTau
