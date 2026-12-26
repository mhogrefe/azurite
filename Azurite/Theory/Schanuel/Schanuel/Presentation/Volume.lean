/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Volume.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Basic
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Site
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Defs

set_option linter.all false -- as in the upstream build

section

/-!
First-order asymptotics for the direct sum rule (§B1).

A term of dimension `d` has log-price `x + b log d` where `b = h + t/2`,
`t` the thermal parameter λ. The exponent in the direct sum rule however
involves `w = width + t/2`. Extracting the leading dimension weight
gives a form with no need to handle `d=0` separately.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumAsymptotics

open Real

/-- Term appearing in the exponential sum. -/
def mass (d x w b : ℝ) : ℝ := d * Real.exp ((x - (w-b) * log d) / w)

@[simp]
theorem mass_zero (x w b : ℝ) : mass 0 x w b = 0 := by simp [mass]

theorem mass_eq {d x w b : ℝ} (hd : 0 < d) (hw : 0 < w) :
    mass d x w b = Real.exp ((x + b * log d) / w) := by
  unfold mass
  conv_lhs => lhs; rw [← exp_log hd]
  rw [← exp_add]
  congr 1
  field_simp
  ring

variable {I : Type} [Fintype I] {d : I → ℝ}

/-- Entropy contribution multiplied by total dimension. -/
def income (d : I → ℝ) : ℝ :=
  (∑ i, d i) * log (∑ i, d i) - ∑ i, d i * log (d i)

theorem income_nonneg (hd : ∀ i, 0 ≤ d i) : 0 ≤ income d := by
  unfold income
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro i hi
  rw [← mul_sub]
  rcases (hd i).eq_or_lt with e | h
  · rw [← e, zero_mul]
  exact mul_nonneg h.le (sub_nonneg.mpr (log_le_log h
    (Finset.single_le_sum (fun j _ => hd j) hi)))

section exp
variable {x : I → ℝ} {y : ℝ}

private theorem logmean_lower (hd : ∀ i, 0 ≤ d i)
    (h : ∑ i, d i * exp (x i) ≤ (∑ i, d i) * exp y) :
    ∑ i, d i * x i ≤ (∑ i, d i) * y := by
  have aux := calc
    ∑ i, d i * x i - (∑ i, d i) * y + ∑ i, d i
        = ∑ i, d i * (x i - y + 1) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          simp [mul_add, mul_sub]
    _ ≤ ∑ i, d i * exp (x i - y) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_one_le_exp _) (hd i)
    _ = (∑ i, d i * exp (x i)) / exp y := by simp [exp_sub, ← mul_div_assoc, Finset.sum_div]
    _ ≤ ∑ i, d i := (div_le_iff₀ (exp_pos y)).mpr h
  linarith only [aux]

private theorem logmean_upper {M : ℝ} (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 < d i → |x i| ≤ M) (hm : M ≤ 1)
    (h : (∑ i, d i) * exp y ≤ ∑ i, d i * exp (x i)) :
    (∑ i, d i) * y ≤ ∑ i, d i * x i + (∑ i, d i) * M ^ 2 := by
  have aux := calc
    (∑ i, d i) * (y + 1) ≤ (∑ i, d i) * exp y :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (Finset.sum_nonneg (fun i _ => hd i))
    _ ≤ ∑ i, d i * exp (x i) := h
    _ ≤ ∑ i, d i * (x i + M ^ 2 + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hd i).eq_or_lt with e | p
      · rw [← e, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ p.le
      have hx' := hx i p
      have h1 := abs_exp_sub_one_sub_id_le (hx'.trans hm)
      have h2 : x i ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx' _
      linarith only [(le_abs_self _).trans (h1.trans h2)]
  simp only [mul_add, mul_one, Finset.sum_add_distrib, add_le_add_iff_right] at aux
  rwa [← Finset.sum_mul] at aux

end exp

variable {x : I → ℝ} {y w b D : ℝ}

private theorem split :
    ∑ i, d i * ((x i - (w-b) * log (d i)) / w) =
    ((∑ i, d i * x i) - (w-b) * (∑ i, d i * log (d i))) / w := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intros; ring

/-- No remainder needed in the lower bound. -/
theorem lower (hd : ∀ i, 0 ≤ d i) (hD : D = ∑ i, d i) (hw : 0 < w)
    (h : ∑ i, mass (d i) (x i) w b ≤ mass D y w b) :
    ∑ i, d i * x i + (w-b) * income d ≤ D * y := by
  subst D
  have k := logmean_lower hd h
  rw [split, ← mul_div_assoc, div_le_div_iff_of_pos_right hw] at k
  unfold income
  linarith only [k]

theorem upper {M : ℝ} (hd : ∀ i, 0 ≤ d i) (hD : D = ∑ i, d i) (hw : 0 < w)
    (hx : ∀ i, 0 < d i → |x i - (w-b) * log (d i)| ≤ M) (hm : M ≤ w)
    (h : mass D y w b ≤ ∑ i, mass (d i) (x i) w b) :
    D * y ≤ ∑ i, d i * x i + (w-b) * income d + D * (M ^ 2 / w) := by
  subst D
  have l (i) (hi : 0 < d i) :
      |(x i - (w-b) * log (d i)) / w| ≤ M / w := by
    rw [abs_div, abs_of_pos hw]
    exact (div_le_div_iff_of_pos_right hw).mpr (hx i hi)
  have k := logmean_upper hd l ((div_le_one hw).mpr hm) h
  rw [split, div_pow, sq w, ← div_div, ← mul_div_assoc _ (_ / _) w, ← add_div,
      ← mul_div_assoc, div_le_div_iff_of_pos_right hw] at k
  unfold income
  linarith only [k]

theorem income_le (hd : ∀ i, 0 ≤ d i) :
    income d ≤ (∑ i, d i) * log (Fintype.card I) := by
  rcases isEmpty_or_nonempty I with h | h
  · simp [income]
  let c : ℝ := Fintype.card I
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 ≤ (∑ i, d i) := Finset.sum_nonneg (fun i _ => hd i)
  rcases hD.eq_or_lt with e | hD'
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).mp e.symm
    simp [income, fun i => hz i (Finset.mem_univ i)]

  have hl := lower (x := fun _ => 0) (y := log c) (w := 1) (b := 0) hd rfl one_pos
  simp only [mul_zero, Finset.sum_const_zero, zero_add, sub_zero, one_mul] at hl
  apply hl
  rw [mass_eq hD' one_pos, zero_mul, add_zero, div_one, exp_log hc]
  have h' : c = ∑ _ : I, (1 : ℝ) := by simp [c]
  rw [h']
  apply Finset.sum_le_sum
  intro i _
  rcases (hd i).eq_or_lt with e | hi
  · rw [← e, mass_zero]; exact zero_le_one
  rw [mass_eq hi one_pos]
  simp

open Filter Topology

variable {α : Type*} {l : Filter α}

theorem tends {f : I → α → ℝ} {g W B : α → ℝ} {r : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hD : D = ∑ i, d i)
    (hf : ∀ i, Tendsto (f i) l (𝓝 (x i)))
    (hWB : Tendsto (fun a => W a - B a) l (𝓝 r))
    (hW : Tendsto W l atTop)
    (h : ∀ᶠ a in l, mass D (g a) (W a) (B a) =
      ∑ i, mass (d i) (f i a) (W a) (B a)) :
    Tendsto (fun a => D * g a) l (𝓝 (∑ i, d i * x i + r * income d)) := by
  let k (i) := |x i - r * log (d i)| + 1
  have hk (i) : 0 ≤ k i := add_nonneg (abs_nonneg _) zero_le_one
  let M := ∑ i, k i
  have hv : ∀ᶠ a in l, ∀ i, |f i a - (W a - B a) * log (d i)| ≤ M := by
    rw [Filter.eventually_all]
    intro i
    have t := ((hf i).sub (hWB.mul_const (log (d i)))).abs
    exact t.eventually (ge_mem_nhds ((show |x i - r * log (d i)| < k i from
        lt_add_one _).trans_le (Finset.single_le_sum (fun j _ => hk j) (Finset.mem_univ i))))

  have tf := (tendsto_finsetSum Finset.univ (fun i _ => (hf i).const_mul (d i))).add
    (hWB.mul_const (income d))
  have tu := tf.add (((tendsto_const_nhds (x := M ^ 2)).div_atTop hW).const_mul D)
  rw [mul_zero, add_zero] at tu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tf tu
  · filter_upwards [hW.eventually (eventually_gt_atTop 0), h] with a ha he
    exact lower hd hD ha he.ge
  · filter_upwards [hW.eventually (eventually_gt_atTop 0),
      hW.eventually (eventually_ge_atTop M), h, hv] with a ha hm he hv'
    exact upper hd hD ha (fun i _ => hv' i) hm he.le

theorem mass_rpow {d p w b : ℝ} (hd : 0 < d) (hp : 0 < p) (hw : 0 < w) :
    mass d (log p - b * log d) w b = p ^ w⁻¹ := by
  rw [mass_eq hd hw, sub_add_cancel, Real.rpow_def_of_pos hp, div_eq_mul_inv]

/-- Equal dimensions one; uniform remainder for bounded pitches. -/
theorem equal [Nonempty I] {M : ℝ} (hw : 0 < w)
    (hx : ∀ i, |x i| ≤ M) (hm : M ≤ w)
    (h : mass (Fintype.card I) y w w = ∑ i, exp (x i / w)) :
    let m := (∑ i, x i) / Fintype.card I
    m ≤ y ∧ y ≤ m + M ^ 2 / w := by
  dsimp only
  have hc : (Fintype.card I : ℝ) = ∑ _ : I, (1 : ℝ) := by simp
  have hc' : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h' : mass (Fintype.card I) y w w = ∑ i, mass 1 (x i) w w := by rw [h]; simp [mass]
  have hl := lower (fun _ => zero_le_one) hc hw h'.ge
  have ht : ∀ i, (0 : ℝ) < 1 → |x i - (w-w) * log 1| ≤ M := by simpa using hx
  have hu := upper (fun _ => zero_le_one) hc hw ht hm h'.le
  simp only [one_mul, sub_self, zero_mul, add_zero] at hl hu
  constructor
  · rw [div_le_iff₀' hc']; exact hl
  · rw [← sub_le_iff_le_add, le_div_iff₀' hc', mul_sub, sub_le_iff_le_add]
    exact hu

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumAsymptotics
end
end

end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor ThermalPrice Filter Topology
open scoped Classical

structure VolumeData where
  /-- λ, thermal parameter -/
  t : ℝ
  price : Thermal t
  side : Side

def VolumeData.flip (b : VolumeData) : VolumeData := { b with side := b.side.flip }
def VolumeData.hub (b : VolumeData) (h : ℝ) : Plane := b.side.hub h

theorem VolumeData.tpos (b : VolumeData) : 0 < b.t := b.price.tpos

@[simp] theorem VolumeData.flip_t (b : VolumeData) : b.flip.t = b.t := rfl
@[simp] theorem VolumeData.flip_price (b : VolumeData) : b.flip.price = b.price := rfl
@[simp] theorem VolumeData.flip_side (b : VolumeData) : b.flip.side = b.side.flip := rfl

@[simp] theorem VolumeData.flip_flip (b : VolumeData) : b.flip.flip = b := by simp [VolumeData.flip]

namespace PortLayout

def bank (m : PortLayout) : Layout Plane m.port := m.net.map wall

def scene (m : PortLayout) (p : Plane) (X : Type) : Layout Plane (X × m.port) :=
  (Layout.atom p X).prod m.bank

theorem bank_rel (m : PortLayout) (a : Plane) (x y : m.port) :
    m.bank.rel a x y ↔ ∀ r, wall r = a → m.net.rel r x y :=
  Layout.rel_map ..

theorem bank_rel_wall (m : PortLayout) (r : ℝ) (x y : m.port) :
    m.bank.rel (wall r) x y ↔ m.net.rel r x y :=
  Layout.rel_map_of_injective _ _ wall_injective ..

theorem bank_supp (m : PortLayout) :
    m.bank.supp ⊆ m.sites.image wall := by
  rw [bank, Layout.supp_map]
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.mem_image_of_mem _ ((m.mem_sites y).mpr (.inr hy))

theorem scene_supp (m : PortLayout) (p : Plane) (X : Type) :
    (m.scene p X).supp ⊆ (↑(insert p (m.sites.image wall)) : Set Plane) := by
  intro a ha
  rw [Finset.mem_coe, Finset.mem_insert]
  rcases Layout.supp_prod _ _ ha with h | h
  · exact Or.inl (Layout.supp_atom _ _ h)
  · exact Or.inr (m.bank_supp h)

theorem prod_bank (m n : PortLayout) : (m.prod n).bank = m.bank.prod n.bank :=
  Layout.map_prod ..

theorem atom_bank (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (atom y X).bank = Layout.atom (wall y) X :=
  Layout.map_atom ..

end PortLayout

namespace Gen

variable {X : Type}

/-- Exponential price at a finite hub. -/
def face (g : Gen X) [Finite X] (b : VolumeData) (h : ℝ) : ℝ :=
  if _ : Nonempty X then
    b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat)
  else 0

/-- Prelimit expression. -/
def fee (g : Gen X) [Fintype X] (b : VolumeData) (h : ℝ) : ℝ :=
  Real.log (g.face b h) - (h + b.t / 2) * Real.log (Fintype.card X)

/-- Volume per dimension, infimum along the hub line; zero for empty register. -/
def vol (g : Gen X) [Fintype X] (b : VolumeData) : ℝ :=
  ⨅ h, g.fee b h

/-- Total volume. -/
def total (g : Gen X) [Fintype X] (b : VolumeData) : ℝ :=
  Fintype.card X * g.vol b

variable (g : Gen X) (b : VolumeData) (h : ℝ)

theorem vec_ne [Nonempty X] : vec g.mat ≠ 0 := by
  intro he
  have hm : g.mat = 0 := Matrix.ext fun i j => congrFun he (i,j)
  rcases g.surj (fun _ => 1) with ⟨v, hv⟩
  rw [hm, Matrix.zero_mulVec] at hv
  exact zero_ne_one (congrFun hv Classical.ofNonempty)

theorem face_eq [Finite X] [Nonempty X] :
    g.face b h = b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat) :=
  dite_eq_left ‹_›

theorem face_pos [Finite X] [Nonempty X] : 0 < g.face b h := by
  rw [face_eq]
  exact b.price.pos _ g.vec_ne

theorem face_empty [Finite X] [IsEmpty X] : g.face b h = 0 := by
  rw [face, dite_eq_right (not_nonempty_iff.mpr ‹_›)]

variable [Fintype X]

theorem fee_empty [IsEmpty X] : g.fee b h = 0 := by
  simp [fee, face_empty]

theorem vol_empty [IsEmpty X] : g.vol b = 0 := by
  simp [vol, fee_empty]

theorem total_empty [IsEmpty X] : g.total b = 0 := by
  simp [total]

theorem fee_mass {w : ℝ} (hw : 0 < w) :
    SumAsymptotics.mass (Fintype.card X) (g.fee b h) w (h + b.t / 2) = g.face b h ^ w⁻¹ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [face_empty, Real.zero_rpow, hw.ne']
  · exact SumAsymptotics.mass_rpow (by positivity) (g.face_pos b h) hw

end Gen

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
