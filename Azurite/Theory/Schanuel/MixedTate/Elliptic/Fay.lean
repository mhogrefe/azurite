/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Fay.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.MixedTate.Elliptic.Theta

set_option linter.all false -- as in the upstream build

/-!
# Theta and addition on the elliptic curve

Two Fay identities for the Kronecker function. These will also be useful
for cyclic identities involving many factors. We use a log derivative of
the second identity to derive the chord law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair UpperHalfPlane

variable {x y z : ℂ} {τ : ℍ} {w : ℂ}

lemma ne_of_off (hx : x ∉ lat τ) : x ≠ 0 := fun e => hx (e ▸ (lat τ).zero_mem)

/-- Kronecker function. -/
def kron (τ : ℍ) (x w : ℂ) := theta τ (x + w) / (theta τ x * theta τ w)

namespace Kron

lemma joint (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    Joint (kron τ) x w :=
  ((joint_theta τ _).slice.comp (analyticAt_fst.add analyticAt_snd)).div
    (((joint_theta τ _).slice.comp analyticAt_fst).mul
      ((joint_theta τ _).slice.comp analyticAt_snd)) (mul_ne_zero (theta_ne hx) (theta_ne hw))

lemma symm (τ : ℍ) (x w : ℂ) : kron τ x w = kron τ w x := by
  rw [kron, kron, add_comm x, mul_comm]

lemma one (τ : ℍ) (x w : ℂ) : kron τ (x+1) w = kron τ x w := by
  simp [kron, add_right_comm x 1 w, theta_one]

lemma tau (τ : ℍ) (x w : ℂ) : kron τ (x+τ) w = ex (-w) * kron τ x w := by
  rw [kron, add_right_comm x _ w, theta_tau, theta_tau, ← sub_sub,
    sub_eq_add_neg _ w, ex_add, ← neg_mul, mul_assoc, mul_assoc,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _)), mul_div_assoc]
  rfl

def hat (τ : ℍ) (w x : ℂ) :=
  theta τ (x+w) / (thetaUnit τ x * theta τ w)

def reg (τ : ℍ) (w : ℂ) := dslope (hat τ w) 0

lemma hat_zero (hw : w ∉ lat τ) : hat τ w 0 = 1 := by
  simp [hat, thetaUnit_zero, theta_ne hw]

lemma hat_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (hat τ w) 0 :=
  ((joint_theta τ _).slice.comp (analyticAt_id.add analyticAt_const)).div
    ((joint_thetaUnit τ).slice.mul analyticAt_const)
    (mul_ne_zero (by simp [thetaUnit_zero]) (theta_ne hw))

lemma hat_div (τ : ℍ) (x w : ℂ) : kron τ x w = hat τ w x / x := by
  rw [kron, theta_factor τ x, mul_assoc, hat, div_div, mul_comm x]

lemma reg_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (reg τ w) 0 := ana_dslope (hat_ana hw)

lemma reg_zero (hw : w ∉ lat τ) : reg τ w 0 = L τ w := by
  have e := L0_zero τ
  rw [L0, thetaUnit_zero, div_one] at e
  have d := (deriv_theta (τ := τ) (z := 0+w) (by simpa)).comp_add_const 0 w
  rw [reg, dslope_same]
  refine (d.div (((joint_thetaUnit τ).slice.differentiableAt.hasDerivAt).mul_const (theta τ w))
    (by simp [thetaUnit_zero, theta_ne hw])).deriv.trans ?_
  rw [e]
  simp [thetaUnit_zero]
  have := theta_ne hw
  field_simp

lemma regular (hx : x ≠ 0) (hw : w ∉ lat τ) : kron τ x w = 1/x + reg τ w x := by
  have e := sub_smul_dslope (hat τ w) 0 x
  rw [sub_zero, smul_eq_mul, hat_zero hw] at e
  rw [hat_div, reg]
  field_simp
  linear_combination -e

def d (τ : ℍ) (x w : ℂ) := deriv (kron τ x) w

lemma hasDeriv (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (kron τ x) (d τ x w) w :=
  (joint hx hw).slice.differentiableAt.hasDerivAt

lemma hasDeriv_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (fun z => kron τ z w) (d τ w x) x := by
  simp_rw [symm τ _ w]
  exact hasDeriv hw hx

lemma d_eq (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ x w = deriv (theta τ) (x+w) / (theta τ x * theta τ w) - L τ w * kron τ x w := by
  have he := ((joint_theta τ (x+w)).slice.differentiableAt.hasDerivAt.comp_const_add x w).div
    ((deriv_theta hw).const_mul (theta τ x)) (mul_ne_zero (theta_ne hx) (theta_ne hw))
  rw [(hasDeriv hx hw).unique he, kron]
  have := theta_ne hx; have := theta_ne hw
  field_simp

lemma d_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ w x = d τ x w + (L τ w - L τ x) * kron τ x w := by
  rw [d_eq hx hw, d_eq hw hx, symm τ w x, add_comm w x, mul_comm (theta _ w)]
  ring

private lemma kron_shift (τ : ℍ) (x y w p a : ℂ)
    (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
    kron τ (x+p) w * kron τ (y-p) w = kron τ x w * kron τ y w := by
  rw [h, mul_comm a, mul_assoc, ← h, sub_add_cancel]

/-- Product at opposite arguments. -/
lemma prod_neg (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    kron τ x w * kron τ (-x) w = ℘[stdPair τ] w - ℘[stdPair τ] x := by
  let f t := kron τ t w * kron τ (-t) w + ℘[stdPair τ] t
  have hp p a (hl : p ∈ lat τ) (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
      Per f p := .of_periodic fun t => by
    unfold f; rw [per_X hl t, neg_add, ← sub_eq_add_neg, kron_shift _ _ _ _ _ _ h]
  have h1 := hp 1 1 (one_lat τ) fun t => by rw [one,one_mul]
  have hτ := hp _ _ (tau_mem τ) fun t => tau τ t w
  have hf t (ht : t ∉ lat τ) : AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul
      ((joint (off_neg ht) hw).transp.slice.comp analyticAt_id.neg)).add (ana_X ht)

  have h0 : ExtHol f 0 := by
    have hg : AnalyticAt ℂ (fun t => reg τ w (-t)) 0 :=
      (show AnalyticAt ℂ (reg τ w) (-0) by simpa using reg_ana hw).comp analyticAt_id.neg
    let r t := reg τ w (-t) - reg τ w t
    have ha : AnalyticAt ℂ (dslope r 0) 0 := ana_dslope (hg.sub (reg_ana hw))
    refine ⟨_, (ha.add ((reg_ana hw).mul hg)).add
      ((stdPair τ).analyticAt_weierstrassPExcept 0), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    have he : dslope r 0 t = (reg τ w (-t) - reg τ w t) / t := by
      rw [eq_div_iff ht,mul_comm,← smul_eq_mul]
      simpa [r] using sub_smul_dslope r 0 t
    dsimp only [Pi.add_apply,Pi.mul_apply,f]
    rw [he, regular ht hw, regular (neg_ne_zero.mpr ht) hw, expand_X]
    field_simp
    ring
  have e := elliptic_const (stdPair τ) hτ h1
    (ext_lattice (L := stdPair τ) hτ h1 h0 (fun t ht => .analytic (hf t ht))) x w
  rw [fill_apply (hf _ hx).continuousAt, fill_apply (hf _ hw).continuousAt] at e
  have hzero : kron τ (-w) w = 0 := by simp [kron,theta_zero]
  simp only [f,hzero,mul_zero,zero_add] at e
  exact eq_sub_of_add_eq e

end Kron

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
