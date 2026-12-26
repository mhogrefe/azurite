/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Calibration/Cost.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.ProductFormula
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Register

set_option linter.all false -- as in the upstream build

section

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Places
open scoped Topology

structure Plan where
  U : Ultrafilter ℕ
  k : ℕ → ℕ
  k_large (n) : 2 ≤ k n
  k_grows : Tendsto k U atTop
  η : ℝ
  margin : η ∈ Set.Ioo (0 : ℝ) 1
  μ : ℕ → Law
  P : Type
  [finiteP : Finite P]
  packet : ℕ → P → Set Arch
  mass (n s) : (k n : ℝ) ^ (η-1) ≤ (μ n).mass (packet n s)

attribute [instance] Plan.finiteP

/-- Classical labels will be converted to words on this number of sites. -/
abbrev sites (b : ℕ) : ℕ := 2^b

lemma sites_pos (b) : 0 < sites b := pow_pos (by decide) _

abbrev Site (b : ℕ) := Fin (sites b)

def cloud : Ultrafilter ℕ := hyperfilter ℕ

lemma cloud_le : ↑cloud ≤ (atTop : Filter ℕ) := Nat.hyperfilter_le_atTop

lemma sites_grows : Tendsto sites cloud atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).mono_left cloud_le

namespace Plan

variable (p : Plan)

/-- `k` as a real. -/
def K (n : ℕ) : ℝ := p.k n

lemma two_le_K (n) : 2 ≤ p.K n := by unfold K; exact_mod_cast p.k_large n

lemma one_lt_K (n) : 1 < p.K n := one_lt_two.trans_le (p.two_le_K n)

lemma K_pos (n) : 0 < p.K n := zero_lt_one.trans (p.one_lt_K n)

lemma log_K_pos (n) : 0 < Real.log (p.K n) := Real.log_pos (p.one_lt_K n)

lemma K_grows : Tendsto p.K p.U atTop := tendsto_natCast_atTop_atTop.comp p.k_grows

/-- The thermal unit (metric here measured on the macro scale).

At `n` fixed, temperature `K n` along the vertical axis refers to
physical position `t n b * K n`. A top-end temperature move of size
`K n` on a label of size `d` should cost square distance
`log d / log (K n)` on the word register.
-/
def t (n b : ℕ) : ℝ := √(2 / (p.K n ^ 2 * Real.log (p.K n)) / sites b)

lemma t_pos (n b) : 0 < p.t n b :=
  Real.sqrt_pos.2 <| div_pos
    (div_pos zero_lt_two (mul_pos (pow_pos (p.K_pos _) _) (p.log_K_pos _)))
    (Nat.cast_pos.mpr (sites_pos _))

lemma t_sq_sites (n b) :
    p.t n b ^ 2 * sites b = 2 / (p.K n ^ 2 * Real.log (p.K n)) := by
  have s : (0 : ℝ) < sites b := Nat.cast_pos.mpr (sites_pos _)
  rw [t, Real.sq_sqrt, div_mul_cancel₀ _ s.ne']
  exact (div_pos (div_pos zero_lt_two
    (mul_pos (pow_pos (p.K_pos _) _) (p.log_K_pos _))) s).le

lemma t_small (n) : Tendsto (p.t n) cloud (𝓝 0) := by
  simpa only [Real.sqrt_zero] using!
    ((tendsto_const_nhds (x := 2 / (p.K n ^ 2 * Real.log (p.K n)))).div_atTop
      (tendsto_natCast_atTop_atTop.comp sites_grows)).sqrt

/-- Slack exponent, spending a small fixed fraction of the packet exponent. -/
def a : ℝ := p.η / 16

lemma a_pos : 0 < p.a := div_pos p.margin.1 (by norm_num)

lemma a_lt : p.a < 1 := by
  rw [a, div_lt_iff₀ (by norm_num : (0:ℝ) < 16), one_mul]
  exact p.margin.2.trans (by norm_num)

def h (n : ℕ) : ℝ := p.K n ^ p.a

lemma one_lt_h (n) : 1 < p.h n := Real.one_lt_rpow (p.one_lt_K _) p.a_pos

lemma h_pos (n) : 0 < p.h n := zero_lt_one.trans (p.one_lt_h n)

lemma h_grows : Tendsto p.h p.U atTop := (tendsto_rpow_atTop p.a_pos).comp p.K_grows

lemma h_pow (n) : p.h n ^ 16 = p.K n ^ p.η := by
  rw [h, ← Real.rpow_mul_natCast (p.K_pos _).le]
  rw [a, show p.η / 16 * (16:ℕ) = p.η by push_cast; ring]

lemma h_pow_lt (n) : p.h n ^ 16 < p.K n := by
  rw [h_pow]
  exact (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) p.margin.2).trans_eq
    (Real.rpow_one _)

lemma mass_h (n s) :
    p.h n ^ 16 / p.K n ≤ (p.μ n).mass (p.packet n s) := by
  have h : p.K n ^ (p.η - 1) ≤ (p.μ n).mass (p.packet n s) := p.mass n s
  simpa only [Real.rpow_sub (p.K_pos n), Real.rpow_one, h_pow] using h

end Plan

structure Waist (p : Plan) where
  β : ℝ
  lower : 1 - p.a < β
  upper : β < 1

namespace Waist

variable {p : Plan} (w : Waist p)

def S (n : ℕ) : ℝ := p.K n ^ w.β

lemma β_pos : 0 < w.β := (sub_pos.mpr p.a_lt).trans w.lower

lemma one_lt_S (n) : 1 < w.S n := Real.one_lt_rpow (p.one_lt_K _) w.β_pos

lemma S_pos (n) : 0 < w.S n := zero_lt_one.trans (w.one_lt_S n)

lemma S_grows : Tendsto w.S p.U atTop := (tendsto_rpow_atTop w.β_pos).comp p.K_grows

lemma S_lt (n) : w.S n < p.K n :=
  (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) w.upper).trans_eq (Real.rpow_one _)

lemma K_lt (n) : p.K n < w.S n * p.h n := by
  rw [S, Plan.h, ← Real.rpow_add (p.K_pos _)]
  exact (Real.rpow_one _).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) (sub_lt_iff_lt_add.mp w.lower))

end Waist

/-! ## Sampling circles

`false` = outer circle, `true` = inner circle.
The (typically k-dependent) log-scale is `S`. We use absolute coordinates
`Phase.z` and coordinates relative to the outer circle `Phase.shrink`.
-/

def outer (S : ℝ) : ℝ := Real.exp (-(4*S/5))

lemma outer_pos (S) : 0 < outer S := Real.exp_pos _

abbrev Phase := Bool × Circle

namespace Phase

def shrink (S : ℝ) (q : Phase) : ℂ :=
  if q.1 then (Real.exp (-(S/5)) : ℝ) * (q.2 : ℂ) else (q.2 : ℂ)

def z (S : ℝ) (q : Phase) : ℂ := outer S * shrink S q

lemma shrink_false (S) (x : Circle) : shrink S (false, x) = x := rfl
lemma shrink_true (S) (x : Circle) : shrink S (true, x) =
    Real.exp (-(S/5)) * (x : ℂ) := rfl

lemma z_false (S) (x : Circle) : z S (false, x) = outer S * (x : ℂ) := rfl
lemma z_true (S) (x : Circle) : z S (true, x) = Real.exp (-S) * (x : ℂ) := by
  rw [z, outer, shrink_true, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show -(4*S/5) + -(S/5) = -S by ring]

lemma continuous_shrink (S) : Continuous (shrink S) := by
  have h : Continuous (fun x : Circle => (x : ℂ)) := continuous_subtype_val
  rw [continuous_prod_of_discrete_left]
  rintro (_ | _)
  · exact h
  · exact continuous_const.mul h

lemma continuous_z (S) : Continuous (z S) :=
  continuous_const.mul (continuous_shrink S)

variable {S : ℝ}

lemma norm_shrink_le_one (h : 0 ≤ S) (q : Phase) : ‖shrink S q‖ ≤ 1 := by
  rcases q with ⟨_ | _, x⟩
  · rw [shrink_false, Circle.norm_coe]
  rw [shrink_true, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg h (by norm_num)))

lemma norm_z_le (h : 0 ≤ S) (q : Phase) : ‖z S q‖ ≤ outer S := by
  rw [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (outer_pos _).le]
  exact mul_le_of_le_one_right (outer_pos _).le (norm_shrink_le_one h q)

lemma norm_z_le_one (h : 0 ≤ S) (q : Phase) : ‖z S q‖ ≤ 1 :=
  (norm_z_le h q).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (mul_nonneg (by norm_num) h) (by norm_num))))

lemma le_norm_z (h : 0 ≤ S) (q : Phase) : Real.exp (-S) ≤ ‖z S q‖ := by
  rcases q with ⟨_ | _, x⟩
  · rw [z_false, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (outer_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [z_true, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

end Phase

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
end
end

end

/-!
# Calibration cost predicates

All estimates are macro-eventually then cloud-eventually.
These deliberately require only a simple power saving.

* `Budget` asks a cost to be small like `K^{-1+3a}`. This is the
  regime for row tests covered by the calibration.
* `Cheap` means precisely `Budget` after multiplying a raw cost
  (such as a log height) by the thermal unit `t`.
* `Fits` is a size cutoff, used to control the error arising from
  the per-bit `t²` thermal correction.
* A `Rack` fixes on which coordinates a computation will take place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Presentation
open scoped Topology

/-- A prescription of wires. `X n` is the cloud register. -/
abbrev Rack := ℕ → Reg ℕ

abbrev Rack.prod (X Y : Rack) : Rack := fun n => (X n).prod (Y n)

/-- The dimensions on the rack, as reals. -/
def Rack.dim (X : Rack) (n b : ℕ) : ℝ := (X n).dim b

lemma Rack.dim_pos (X : Rack) (n b) : 0 < X.dim n b := (X n).dim_pos b

lemma Rack.one_le_dim (X : Rack) (n b) : 1 ≤ X.dim n b :=
  Nat.one_le_cast.mpr Fintype.card_pos

lemma Rack.dim_prod (X Y : Rack) (n b) :
    (X.prod Y).dim n b = X.dim n b * Y.dim n b :=
  (X n).dim_prod _ _

namespace Plan

variable (p : Plan)

def Bounded (c : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ C

def Budget (c : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ C * p.h n ^ 3 / p.K n

def Cheap (c : ℕ → ℕ → ℝ) : Prop :=
  p.Budget (fun n b => p.t n b * c n b)

def Fits (d : ℕ → ℕ → ℝ) : Prop :=
  p.Bounded (fun n b => p.t n b ^ 2 * p.K n ^ 2 * Real.log (d n b))

def Sized (X : Rack) : Prop := p.Fits X.dim

variable {p}
variable {c d : ℕ → ℕ → ℝ}

private lemma map_scale_mono {n : ℕ} {x y : ℝ} (h : x ≤ y) :
    x * p.h n ^ 3 / p.K n ≤ y * p.h n ^ 3 / p.K n :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (pow_pos (p.h_pos n) _).le) (p.K_pos n).le

lemma Bounded.const (a : ℝ) : p.Bounded (fun _ _ => a) :=
  ⟨a, .of_forall fun _ => .of_forall fun _ => le_rfl⟩

lemma Bounded.mono (hc : p.Bounded c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Bounded d := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨a, ?_⟩
  filter_upwards [h, ha] with n hn en
  filter_upwards [hn, en] with b hb eb using hb.trans eb

lemma Bounded.witness (hc : p.Bounded c) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ a := by
  obtain ⟨a,ha⟩ := hc
  exact ⟨max a 1, le_max_right ..,
    ha.mono fun _ hn => hn.mono fun _ hb => hb.trans (le_max_left ..)⟩

lemma Bounded.add (hc : p.Bounded c) (hd : p.Bounded d) :
    p.Bounded (fun n b => c n b + d n b) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨w,hw⟩ := hd
  refine ⟨a + w, ?_⟩
  filter_upwards [ha,hw] with n hn en
  filter_upwards [hn,en] with b hb eb using add_le_add hb eb

lemma Budget.zero : p.Budget (fun _ _ => 0) :=
  ⟨0, .of_forall fun _ => .of_forall fun _ => by rw [zero_mul, zero_div]⟩

lemma Budget.mono (hc : p.Budget c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Budget d := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨a, ?_⟩
  filter_upwards [h,ha] with n hn en
  filter_upwards [hn,en] with b hb eb using hb.trans eb

lemma Budget.add (hc : p.Budget c) (hd : p.Budget d) :
    p.Budget (fun n b => c n b + d n b) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨w,hw⟩ := hd
  refine ⟨a + w, ?_⟩
  filter_upwards [ha,hw] with n hn en
  filter_upwards [hn,en] with b hb eb
  exact (add_le_add hb eb).trans_eq (by rw [add_mul, add_div])

lemma Budget.const_mul (hc : p.Budget c) {m} (h : 0 ≤ m) :
    p.Budget (fun n b => m * c n b) := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨m * a, ha.mono fun _ hn => hn.mono fun _ hb => ?_⟩
  exact (mul_le_mul_of_nonneg_left hb h).trans_eq (by rw [← mul_div_assoc, ← mul_assoc])

lemma Budget.tiny (h : ∀ᶠ n in p.U, Tendsto (c n) cloud (𝓝 0)) : p.Budget c :=
  ⟨1, h.mono fun n hn => hn.eventually (ge_mem_nhds
    (div_pos (mul_pos zero_lt_one (pow_pos (p.h_pos n) _)) (p.K_pos n)))⟩

lemma Budget.weak (hc : p.Budget c) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ p.h n ^ 4 / p.K n := by
  obtain ⟨a,ha⟩ := hc
  filter_upwards [ha,p.h_grows.eventually (eventually_ge_atTop a)] with n hn en
  filter_upwards [hn] with b hb
  rw [show p.h n ^ 4 = p.h n * p.h n ^ 3 from pow_succ' _ _]
  exact hb.trans (map_scale_mono en)

lemma Budget.le_inv (hc : p.Budget c) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ 1 / p.h n ^ 12 := by
  refine hc.weak.mono fun n hn => hn.mono fun _ hb => hb.trans ?_
  rw [div_le_div_iff₀ (p.K_pos n) (pow_pos (p.h_pos n) _), one_mul, ← pow_add]
  exact (p.h_pow_lt n).le

lemma Budget.small (hc : p.Budget c) {ε} (h : 0 < ε) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ ε := by
  have lim : Tendsto (fun n => 1 / p.h n ^ 12) p.U (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp p.h_grows)
  filter_upwards [hc.le_inv, lim.eventually (ge_mem_nhds h)] with n hn en
  exact hn.mono fun _ hb => hb.trans en

lemma Budget.bounded (hc : p.Budget c) : p.Bounded c := ⟨1, hc.small zero_lt_one⟩

lemma Cheap.budget (hc : p.Cheap c) : p.Budget (fun n b => p.t n b * c n b) := hc

lemma Cheap.constCloud (f : ℕ → ℝ) : p.Cheap (fun n _ => f n) :=
  Budget.tiny (.of_forall fun n => by simpa only [zero_mul] using (p.t_small n).mul_const (f n))

lemma Cheap.const (x : ℝ) : p.Cheap (fun _ _ => x) := Cheap.constCloud _

lemma Cheap.add (hc : p.Cheap c) (hd : p.Cheap d) :
    p.Cheap (fun n b => c n b + d n b) := by
  simpa only [Cheap, mul_add] using hc.budget.add hd.budget

lemma Cheap.mono (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Cheap d :=
  hc.budget.mono (h.mono fun n hn => hn.mono fun b hb =>
    mul_le_mul_of_nonneg_left hb (p.t_pos n b).le)

lemma Cheap.const_mul (hc : p.Cheap c) {m} (h : 0 ≤ m) :
    p.Cheap (fun n b => m * c n b) := by
  simpa only [Cheap, mul_left_comm (p.t _ _) m] using hc.budget.const_mul h

lemma Fits.constCloud (f : ℕ → ℝ) : p.Fits (fun n _ => f n) := by
  refine Budget.bounded (Budget.tiny (.of_forall fun n => ?_))
  simpa using ((p.t_small n).pow 2).mul_const (p.K n ^ 2) |>.mul_const (Real.log (f n))

lemma Fits.const (x : ℝ) : p.Fits (fun _ _ => x) := Fits.constCloud _

lemma Fits.bounded (hd : p.Fits d) :
    p.Bounded (fun n b => p.t n b ^ 2 * p.K n ^ 2 * Real.log (d n b)) := hd

lemma Fits.mono (hc : p.Fits c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, 0 < d n b ∧ d n b ≤ c n b) : p.Fits d :=
  hc.bounded.mono (h.mono fun _ hn => hn.mono fun _ hb =>
    mul_le_mul_of_nonneg_left (Real.log_le_log hb.1 hb.2)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma Fits.mul (hc : p.Fits c) (hd : p.Fits d) : p.Fits (fun n b => c n b * d n b) := by
  obtain ⟨a,ha,h⟩ := (hc.bounded.add hd.bounded).witness
  refine ⟨a, h.mono fun n hn => hn.mono fun b hb => ?_⟩
  dsimp only
  by_cases e : c n b * d n b = 0
  · rw [e, Real.log_zero, mul_zero]
    exact zero_le_one.trans ha
  rw [Real.log_mul (left_ne_zero_of_mul e) (right_ne_zero_of_mul e), mul_add]
  exact hb

lemma Fits.congr (hc : p.Fits c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b = d n b) : p.Fits d :=
  hc.bounded.mono (h.mono fun _ hn => hn.mono fun _ hb => by rw [hb])

variable {X Y : Rack}

lemma Sized.fits (h : p.Sized X) : p.Fits X.dim := h

lemma Sized.prod (hx : p.Sized X) (hy : p.Sized Y) : p.Sized (X.prod Y) :=
  (hx.fits.mul hy.fits).congr
    (.of_forall fun _ => .of_forall fun _ => (X.dim_prod Y ..).symm)

lemma Sized.mono (hx : p.Sized X)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, Y.dim n b ≤ X.dim n b) : p.Sized Y :=
  hx.fits.mono (h.mono fun _ hn => hn.mono fun _ hb => ⟨Y.dim_pos .., hb⟩)

lemma Sized.fst (h : p.Sized (X.prod Y)) : p.Sized X :=
  h.mono (.of_forall fun n => .of_forall fun b => by
    rw [X.dim_prod Y]
    exact le_mul_of_one_le_right (X.dim_pos ..).le (Y.one_le_dim ..))

lemma Sized.snd (h : p.Sized (X.prod Y)) : p.Sized Y :=
  h.mono (.of_forall fun n => .of_forall fun b => by
    rw [X.dim_prod Y]
    exact le_mul_of_one_le_left (Y.dim_pos ..).le (X.one_le_dim ..))

end Plan

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
