/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Places/Global.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.OrbitHull
public import Azurite.Theory.Schanuel.Tensor.Dual.Symmetric
import Azurite.Theory.Schanuel.Tensor.Flat.Compact
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Basic

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-!
# Galois invariance of the limiting profile

Taking an ultralimit over automorphisms fixing the algebraic numbers gives a profile whose value
agrees with the supremum over each orbit.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

def turn (v : Profile) (σ : Arch) : Profile where
  ρ L x := v.ρ L (σ ∘ x)
  nonneg _ _ := v.nonneg ..
  zero {X} _ _ L := by
    rw [show σ ∘ (0 : X → ℂ) = 0 from funext fun _ => map_zero σ]
    exact v.zero _
  mono h := v.mono (h.hom σ)
  prod L x := by
    rw [← v.prod]
    congr 1
    ext
    simp
  weak s := by
    obtain ⟨c,hc,h⟩ := v.weak s
    refine ⟨c,hc,fun L hL _ _ _ x => ?_⟩
    rw [show σ ∘ ∑ i, x i = ∑ i, σ ∘ x i by ext; simp]
    exact h L hL _

lemma turn_cold {v : Profile} (h : TightConic v) (σ : Arch) : TightConic (turn v σ) := by
  constructor
  · intro a b
    have e (I : Type) : σ ∘ shared I Bool ℂ = shared I Bool ℂ := by
      ext
      simp [shared,apply_ite σ]
    simpa [Profile.overhead,Profile.shPrice,Profile.log,turn,e] using h.tight a b
  · intro S X _ _ L x p q a b ha hb
    exact h.conic L (σ ∘ x) p q ha hb

public lemma map_pow_tensor (σ : Arch) (x : X → ℂ) (n : ℕ) :
    σ ∘ tpow x n = tpow (σ ∘ x) n := by
  ext
  simp

variable {w v : Profile}

public lemma span_loss [Finite X] [Nonempty X] (h : v.Good) (L : Layout Plane X)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → X) → ℂ)),
      (∀ x ∈ A, IsSymmetric x) →
      (∀ x ∈ A, v.ρ (L.pow n) x ≤ a ^ n) →
      ∀ x ∈ Submodule.span ℂ A, v.ρ (L.pow n) x ≤ b ^ n := by
  have t : (1:ℝ) < 2 := by norm_num
  filter_upwards [Profile.eventually_span L
    (sub_pos.mpr (Real.logb_lt_logb t ha hab))] with n hn
  have e {r : ℝ} (hr : 0 < r) : (2:ℝ) ^ (Real.logb 2 r * n) = r ^ n := by
    rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) t.ne' hr]
  simpa only [add_sub_cancel, e ha, e (ha.trans hab)] using hn v h (Real.logb 2 a)

public structure Generic (w v : Profile) : Prop extends TightConic v where
  limit : ∃ u : Ultrafilter Auto, ∀ {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → ℂ),
    Tendsto (fun g : Auto => w.ρ L (g.val ∘ x)) u (𝓝 (v.ρ L x))
  pay {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ)
      {a : ℝ} (ha : v.ρ L x < a) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ hull (tpow x n), w.ρ (L.pow n) y ≤ a ^ n

public theorem generic (h : TightConic w) : ∃ v, Generic w v := by
  obtain ⟨u,hu⟩ := rich
  obtain ⟨v,hv,hl⟩ := TightConic.compact u (fun g => turn_cold h g.val)
  refine ⟨v,hv,⟨u,hl⟩,?_⟩
  intro X _ _ L x b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨n,pos,hn⟩ := ((eventually_gt_atTop 0).and
    (span_loss h.tight.good L ((v.nonneg L x).trans_lt ha) hab)).exists
  refine ⟨n,pos,?_⟩
  let A := {y | IsSymmetric y ∧ w.ρ (L.pow n) y ≤ a ^ n}
  suffices hull (tpow x n) ≤ Submodule.span ℂ A from
    fun y hy => hn A (fun _ => And.left) (fun _ => And.right) y (this hy)
  apply hu
  filter_upwards [(hl L x).eventually (gt_mem_nhds ha)] with g hg
  rw [map_pow_tensor]
  exact ⟨isSymmetric_tpow _ _, by rw [w.pow]; exact pow_le_pow_left₀ (w.nonneg ..) hg.le _⟩

namespace Generic

variable [Finite X] [Nonempty X] (h : Generic w v)
include h

lemma bounds (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    w.ρ L (g ∘ x) ≤ v.ρ L x := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n,hn,p⟩ := h.pay L x ha
  refine le_of_pow_le_pow_left₀ hn.ne' ((v.nonneg L x).trans ha.le) ?_
  rw [← w.pow, ← map_pow_tensor]
  exact p _ (Submodule.subset_span ⟨⟨g,hg⟩, rfl⟩)

lemma invariant_le (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    v.ρ L (g ∘ x) ≤ v.ρ L x := by
  obtain ⟨u,hu⟩ := h.limit
  refine le_of_tendsto (hu _ _) (.of_forall fun f => ?_)
  exact h.bounds L x (g := f.val * g) (fun z hz => by
    rw [AlgEquiv.mul_apply, hg z hz, f.property z hz])

public theorem invariant (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    v.ρ L (g ∘ x) = v.ρ L x := by
  refine le_antisymm (h.invariant_le L x hg) ?_
  have f : Fix g.symm := fun z hz => g.injective (by simp [hg z hz])
  simpa [Function.comp_def] using h.invariant_le L (g ∘ x) f

public theorem agree (L : Layout Plane X) {x : X → ℂ} (hx : ∀ i, x i ∈ alpha) :
    v.ρ L x = w.ρ L x := by
  obtain ⟨u,hu⟩ := h.limit
  refine tendsto_nhds_unique_of_eventuallyEq (hu L x) tendsto_const_nhds ?_
  exact .of_forall (fun g => congrArg _ (funext fun i => g.property _ (hx i)))

end Generic

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
end

end

/-!
# Extension of price bounds to complex tensors

After applying an embedding, approximate tensor powers by algebraic tuples in the span of the
Galois orbit. Continuity and an asymptotic bound on the span extend the inequality to ℂ.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
variable {w v : Profile} {σ : Arch} {P : Thermal 1}

open scoped Matrix Matrix.Norms.L2Operator Classical

section

variable [Fintype X] [Fintype Y]

lemma eval_bound [Nonempty X] (h : Generic w v) (hp : AdmissiblePrice P w σ)
    (L : Layout Plane X) (x : X → ℂ) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * eu (σ ∘ x) := by
  refine ge_of_tendsto ((tendsto_id'.mpr
    (nhdsWithin_le_nhds (s := Set.Ioi (v.ρ L x)))).mul_const _) ?_

  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n,pos,bound⟩ := h.pay L x ha
  have hn : 0 ≤ a := le_of_lt ((v.nonneg ..).trans_lt ha)
  change _ ≤ a * _
  apply le_of_pow_le_pow_left₀ pos.ne' (mul_nonneg hn (eu_nonneg _))
  rw [← P.pow, mul_pow, ← eu_tpow, ← map_pow_tensor]
  have hc : IsClosed {y | P.ρ (L.pow n) y ≤ a ^ n * eu y} :=
    isClosed_le (P.continuous _) (by fun_prop)
  refine closure_minimal ?_ hc (dense_hull σ (tpow x n))
  rintro _ ⟨y,⟨hy,hya⟩, rfl⟩
  refine (hp.upper _ hya).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (bound y hy) (eu_nonneg _)

abbrev Rect (n : ℕ) (X Y : Type) := Fin n → X × Y

def flat {n} (x : Rect n X Y → ℂ) : Matrix (Fin n → X) (Fin n → Y) ℂ :=
  Matrix.of fun i j => x (fun l => (i l, j l))

omit [Fintype X] in
lemma flat_pow (M : Matrix X Y ℂ) (y : Y → ℂ) (n : ℕ) :
    flat (tpow (vec M) n) *ᵥ tpow y n = tpow (M *ᵥ y) n := by
  ext i
  simp [Matrix.mulVec, dotProduct, flat, vec, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma flat_op {M : Matrix X Y ℂ} {b : ℝ} (hop : Op M b) (n : ℕ) :
    ‖flat (tpow (vec M) n)‖ ≤ b ^ n :=
  (op_iff ..).mp (by simpa using! Op.pi (fun _ : Fin n => hop))

omit [Fintype X] [Fintype Y] in
lemma flat_cont (n : ℕ) : Continuous (flat (n := n) (X := X) (Y := Y)) := by
  unfold flat
  fun_prop

variable [Nonempty X] [Nonempty Y] (L : Layout Plane X) (R : Layout Plane Y)

lemma pass_kernel (hp : AdmissiblePrice P w σ) {n : ℕ} {x : Rect n X Y → ℂ} {a : ℝ}
    (ha : ∀ z ∈ hull x, w.ρ ((L.prod R).pow n) z ≤ a) (y) :
    P.ρ (L.pow n) (flat (σ ∘ x) *ᵥ y) ≤ a * ‖flat (σ ∘ x)‖ * P.ρ (R.pow n) y := by
  have hc : IsClosed {z : Rect n X Y → ℂ |
      P.ρ (L.pow n) (flat z *ᵥ y) ≤ a * ‖flat z‖ * P.ρ (R.pow n) y} :=
    isClosed_le ((P.continuous _).comp ((flat_cont n).matrix_mulVec continuous_const))
      ((continuous_const.mul (flat_cont n).norm).mul continuous_const)
  refine closure_minimal ?_ hc (dense_hull σ x)
  rintro _ ⟨z,⟨hz,hza⟩, rfl⟩
  have hw : w.ρ ((L.pow n).prod (R.pow n)) (vec (flat z)) ≤ a := by
    refine le_trans ?_ (ha z hz)
    exact w.pull (f := fun p i => (p.1 i, p.2 i))
      (fun _ _ _ e i => ⟨e.1 i,e.2 i⟩) (fun _ => rfl)
  refine (hp.kernel (L.pow n) (R.pow n) (M := flat z) (fun _ _ => hza _)
    (Op.norm _) y).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (P.nonneg ..)

lemma kernel_bound (h : Generic w v) (hp : AdmissiblePrice P w σ)
    {M : Matrix X Y ℂ} {b : ℝ} (hop : Op (M.map σ) b) (y : Y → ℂ) :
    P.ρ L (M.map σ *ᵥ y) ≤ v.ρ (L.prod R) (vec M) * b * P.ρ R y := by
  let c := v.ρ (L.prod R) (vec M)
  have ht : Tendsto (fun a => a) (𝓝[>] c) (𝓝 c) := tendsto_id'.mpr nhdsWithin_le_nhds
  refine ge_of_tendsto ((ht.mul_const b).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n,pos,bound⟩ := h.pay _ _ ha
  have hn : 0 ≤ a := le_of_lt ((v.nonneg ..).trans_lt ha)
  apply le_of_pow_le_pow_left₀ pos.ne'
    (mul_nonneg (mul_nonneg hn hop.1) (P.nonneg ..))
  have e := pass_kernel L R hp bound (tpow y n)
  rw [map_pow_tensor, show σ ∘ vec M = vec (M.map σ) from rfl,
    flat_pow, P.pow, P.pow] at e
  rw [mul_pow,mul_pow]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (flat_op hop n) (pow_nonneg hn n))
    (pow_nonneg (P.nonneg ..) n))

end

public structure Global (v : Profile) : Prop extends Seed v where
  extend {P : Thermal 1} {σ : Arch} : AdmissiblePrice P v σ → ProfileBound P v σ ⊤
  invariant {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x)
    {σ : Arch} : Fix σ → v.ρ L (σ ∘ x) = v.ρ L x

public theorem globals (src : TensorHeight.HeightObstruction) (pay : BridgeBound) : ∃ v, Global v := by
  obtain ⟨w,hw⟩ := seed src pay
  obtain ⟨v,h⟩ := generic hw.toTightConic
  have e {P} {σ} : AdmissiblePrice P v σ ↔ AdmissiblePrice P w σ := by
    constructor
    · intro hp
      exact ⟨fun L x hx => by rw [← h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [← h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
    · intro hp
      exact ⟨fun L x hx => by rw [h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
  refine ⟨v, ⟨h.toTightConic, fun σ => by simpa only [e] using hw.prices σ, ?_⟩,
    fun hp => ⟨?_,?_⟩, h.invariant⟩
  · intro X _ _ L L' r m x hx ints
    have alg i := integral_mem (ints i)
    obtain ⟨σ,P,hP,p⟩ := hw.weak m hx ints
    exact ⟨σ,P,e.mpr hP, by simpa [due,ice,h.agree _ alg] using p⟩
  · intro X _ _ L x _
    rw [Real.rpow_one]
    exact eval_bound h (e.mp hp) L x
  · intro X Y _ _ _ _ L R M _ b hop y
    rw [Real.rpow_one]
    exact kernel_bound L R h (e.mp hp) hop y

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
