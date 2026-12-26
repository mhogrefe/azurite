/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ScalarTest/Register.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Basic
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Carry
public import Azurite.Theory.Schanuel.OAI.Analysis.NegligibleDistance
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.LocalBound
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Grading
import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Shear
import Azurite.Theory.Schanuel.Schanuel.MatrixAction.SignedLength
public import Azurite.Theory.Schanuel.Schanuel.DigitPhase.Decoding
import Azurite.Theory.Schanuel.Schanuel.DigitPhase.Rounding
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations

set_option linter.all false -- as in the upstream build

section

/-!
# Macroscopic phase tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable {X : ι → Type} [∀ i, Alphabet (X i)]

theorem negligible_const (M : DigitScale ι) (c : ℝ) : M.Negligible fun _ => c :=
  M.eval_const (c ^ 2)

/-- Passing a query family. -/
def Wave (W : ScalarTest M) (x : StateFamily M.toScaledFamily X) (z : ∀ i, X i → ℂ) : Prop :=
  M.Negligible fun i => (W.actionFamily i).pay (x i) (z i)

variable {W : ScalarTest M}
variable {x : StateFamily M.toScaledFamily X} {z w : ∀ i, X i → ℂ}

theorem Wave.negligible (h : W.Wave x z) :
    M.Negligible fun i => (W.actionFamily i).pay (x i) (z i) := h

theorem wave {b : ι → ℝ} (hb : M.Negligible b)
    (h : ∀ᶠ i in M.U, (W.actionFamily i).pay (x i) (z i) ≤ b i) : W.Wave x z :=
  hb.mono (fun _ => MatrixAction.pay_nonneg ..) h

theorem Wave.add (hz : W.Wave x z) (hw : W.Wave x w) : W.Wave x (z + w) :=
  wave (hz.negligible.add hw.negligible) (.of_forall fun _ => MatrixAction.pay_add ..)

theorem Wave.sub (hz : W.Wave x z) (hw : W.Wave x w) : W.Wave x (z - w) :=
  wave (hz.negligible.add hw.negligible) (.of_forall fun _ => MatrixAction.pay_sub ..)

theorem wave_equiv (h : W.Wave x (z - w)) : W.Wave x z ↔ W.Wave x w :=
  ⟨fun hz => sub_sub_cancel z w ▸ hz.sub h,
   fun hw => sub_add_cancel z w ▸ h.add hw⟩

theorem Wave.smul (hz : W.Wave x z) {t : ι → ℂ} (B : ℝ)
    (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ B) : W.Wave x (fun i => t i • z i) :=
  wave (hz.negligible.const_mul ⌈B⌉₊) (ht.mono fun _ h =>
    MatrixAction.pay_smul _ _ _ _ (h.trans (Nat.le_ceil _)))

theorem Wave.neg (hz : W.Wave x z) : W.Wave x (-z) :=
  hz.negligible.congr (.of_forall fun _ => (MatrixAction.pay_neg ..).symm)

variable (W)
variable [∀ i, AddCommGroup (X i)]

theorem wave_carry (hx : StateFamily.Caps 0 1 x) (B : ℝ)
    (hz : ∀ᶠ i in M.U, ∀ a, z i a ∈ Arith.gaussian ∧ ‖z i a‖ ≤ B) :
    W.Wave x z := by
  apply wave (negligible_const M (MatrixAction.carryPrice B))
  filter_upwards [hx,hz] with i hi hz
  exact MatrixAction.pay_carry _ hi.lower (fun a => (hz a).1) (fun a => (hz a).2)

variable [MatrixAction.LocalBound]

theorem wave_tiny (hx : StateFamily.Caps 0 1 x)
    (hz : ∀ᶠ i in M.U, ∀ a, ‖z i a‖ ≤ Real.exp (-4*M.k i)) :
    W.Wave x z := by
  apply wave (negligible_const M (MatrixAction.diskBound W.C))
  filter_upwards [hx,hz] with i hi hz
  exact MatrixAction.pay_le _ fun hw => MatrixAction.LocalBound.tiny_fee _
    (by norm_num) (by norm_num) (StateSpace.Lower.switchable hi.lower) hw hz

theorem wave_tiny_carry (hx : StateFamily.Caps 0 1 x) (B : ℝ)
    (hz : ∀ᶠ i in M.U, ∀ a, ‖z i a‖ ≤ B ∧
      ∃ d ∈ Arith.gaussian, ‖z i a - d‖ ≤ Real.exp (-4*M.k i)) :
    W.Wave x z := by
  let d := fun i a => Classical.epsilon fun d =>
    d ∈ Arith.gaussian ∧ ‖z i a - d‖ ≤ Real.exp (-4*M.k i)
  apply (wave_equiv (W.wave_tiny (z := z-d) hx (hz.mono fun _ h a =>
    (Classical.epsilon_spec (h a).2).2))).mpr
  apply W.wave_carry hx (B + 1)
  filter_upwards [hz] with i hi a
  have h : d i a ∈ Arith.gaussian ∧ ‖z i a - d i a‖ ≤ Real.exp (-4*M.k i) :=
    Classical.epsilon_spec (hi a).2
  refine ⟨h.1, ?_⟩
  rw [← sub_sub_cancel (z i a) (d i a)]
  exact (norm_sub_le ..).trans (add_le_add (hi a).1 (h.2.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (M.k_pos i).le))))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# Length lower bounds on a broad band
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

def Broad (M : DigitScale ι) (L : ι → ℕ) : Prop :=
  ∀ᶠ i in M.U, slots (M.r i) ≤ L i

variable {L : ι → ℕ}

theorem broad (h : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) : Broad M L :=
  h.mono fun _ hi => slots_le (M.k_pos _) hi

theorem broad_N (M : DigitScale ι) : Broad M M.N := by
  apply broad
  filter_upwards [M.deep 1] with i hi
  exact (show M.k i ≤ M.N i by simpa using hi).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)

theorem eval_sqrt_mul {f : ι → ℝ} (hf : M.Negligible f) :
    M.eval (fun i => √(M.r i) * f i) = 0 := by
  rw [Scale.eval_eq_zero_iff]
  refine hf.tendsto.congr' (.of_forall fun i => ?_)
  dsimp only
  rw [← mul_assoc]
  congr 1
  nth_rw 2 [← Real.sq_sqrt (M.nonneg i)]
  rw [sq, mul_assoc, ← Real.sqrt_mul (M.nonneg i), DigitScale.weight_mul_r,
    Real.sqrt_one, mul_one]

theorem eval_absorb {x y c : ι → ℝ} (b : ℝ) (hc : M.Negligible c)
    (h : ∀ᶠ i in M.U, x i ≤ y i + b + √(M.r i) * c i) :
    M.eval x ≤ M.eval y := by
  refine (M.eval_mono h).trans_eq ?_
  rw [Scale.eval_add, eval_sqrt_mul hc, Scale.eval_add, DigitScale.eval_const, add_zero, add_zero]

variable [StateSpace.Facts] {W : ScalarTest M} {s : Bool}
  {x : StateFamily M.toScaledFamily (fun i => Line (L i))}

theorem Wave.length (h : W.Wave x (fun _ => color s)) (hL : Broad M L)
    (hx : x.Caps 0 1) : 1 ≤ x.length := by
  rw [← M.eval_r]
  apply eval_absorb 10 (h.negligible.add (negligible_const M 10))
  filter_upwards [hL,hx] with i hL hx
  exact ((W.actionFamily i).peel.color_gain hL s hx.lower).length

theorem double_length (hL : Broad M L) (hx : x.Caps 0 1)
    (h : W.Wave x (fun _ => color true)) (g : W.Wave x (fun _ => color false)) :
    2 ≤ x.length := by
  rw [← mul_one (2 : RealGerm M.U), ← M.eval_r, ← map_ofNat (algebraMap ℝ _) 2,
    ← Scale.eval_const_mul]
  apply eval_absorb 20 (((h.negligible.add g.negligible).add (negligible_const M 2)).const_mul 2)
  filter_upwards [hL,hx] with i hL hx
  exact (W.actionFamily i).double_length hL hx.lower

theorem edge_length [MatrixAction.LocalBound] (hL : Broad M L) (hx : x.Caps 0 1)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    {t : ι → ℂ} (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1)
    (h : W.Wave x (fun i => t i • color s)) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ x.length := by
  rw [← mul_one (algebraMap ℝ (RealGerm M.U) _), ← M.eval_r, ← Scale.eval_const_mul]
  apply eval_absorb 10 (h.negligible.add (negligible_const M 42))
  filter_upwards [hL, hx, ht] with i hL hx ht
  let T := W.actionFamily i
  have hm : T.ShearBound :=
    fun _ _ hy => MatrixAction.LocalBound.soft _ (by norm_num) (by norm_num) (StateSpace.Lower.switchable hy)
  have hz := (Real.exp_pos _).trans_le ht.1
  have hp : T.pay (x i) ((‖t i‖ : ℂ) • color s) ≤ T.pay (x i) (t i • color s) := by
    rw [← div_mul_cancel₀ (‖t i‖:ℂ) (norm_pos_iff.mp hz), mul_smul]
    apply T.pay_unit
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le, div_self hz.ne']
  refine ((T.peel.gold hm hL hb ht.1 ht.2 s hx.lower).mono (add_le_add hp le_rfl)).length.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_of_le_one_left (M.r_pos i).le (by linarith [hb.1])))
    (add_nonneg (MatrixAction.pay_nonneg ..) (by norm_num)))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# Low-band decoder
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable [StateSpace.Facts] [DecodingBounds]
variable (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

omit [StateSpace.Facts] in
private theorem rawTest_lit (L : ι → ℕ) :
    ∃ B, ∀ i, (W.actionFamily i).Lit s B (W.rawTest s L i) := by
  obtain ⟨B,_,h⟩ := DecodingBounds.lit W.C
  exact ⟨B,fun i => h (W.actionFamily i) s (L i)⟩

omit [StateSpace.Facts] in
theorem rawTest_caps (L : ι → ℕ) : (W.rawTest s L).Caps 0 1 :=
  let ⟨_,h⟩ := W.rawTest_lit s L
  .of_forall fun i => (h i).caps

omit [StateSpace.Facts] in
theorem rawTest_wave (L : ι → ℕ) : W.Wave (W.rawTest s L) (fun _ => color s) := by
  obtain ⟨B,h⟩ := W.rawTest_lit s L
  exact wave (negligible_const M B) (.of_forall fun i => (h i).pay)

variable (hL : Broad M L)
include hL
variable {X : ι → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
  {x : StateFamily M.toScaledFamily X}

/-- The decoder, no quasi hypothesis. -/
theorem decode_raw (hx : x.Caps 0 1) (f : ∀ i, X i → Line (L i)) :
    StateFamily.defect f x (W.rawTest s L) = 0 ↔ W.Wave x (fun i => color s ∘ f i) := by
  obtain ⟨B,hb⟩ := W.rawTest_lit s L
  constructor
  · intro h
    have hd : M.Negligible (fun i => StateSpace.displacement (f i) (x i) (W.rawTest s L i)) := by
      unfold StateFamily.defect at h
      refine Scale.negligible_of_sq ((M.eval_const_mul _ (2*(1-0))).trans (by rw [h, mul_zero])) ?_
      filter_upwards [hx] with i hi
      exact StateSpace.displacement_sq_le _ hi.lower (hb i).caps.upper zero_le_one
    apply wave ((((W.rawTest_wave s L).negligible.const_mul 2).add (hd.const_mul 2)).add
      (negligible_const M (MatrixAction.carryPrice 6)))
    filter_upwards [hx] with i hi
    exact MatrixAction.pay_read _ s _ hi.lower (hb i).caps.lower
  · intro h
    refine le_antisymm ?_ (StateFamily.defect_nonneg ..)
    rw [← M.eval_zero]
    apply eval_absorb (B + 10) (h.negligible.add (negligible_const M (B + MatrixAction.carryPrice 6 + 10)))
    filter_upwards [hL,hx] with i hL hi
    rw [zero_add]
    exact (hb i).defect_le hL _ hi.lower

theorem rawTest_live : (W.rawTest s L).Admissible := by
  have hx := W.rawTest_caps s L
  have hw := W.rawTest_wave s L
  refine ⟨⟨0,1,hx⟩,(W.decode_raw s hL hx _).mpr hw,(W.decode_raw s hL hx _).mpr ?_⟩
  refine (wave_equiv (W.wave_carry hx (2+2) ?_)).mpr hw.neg
  refine .of_forall fun i a => ?_
  change color s (-a) - -color s a ∈ _ ∧ ‖color s (-a) - -color s a‖ ≤ _
  exact ⟨by simpa using color_sub_mem s 0 a, (norm_sub_le ..).trans
    (add_le_add (color_le ..) ((norm_neg _).trans_le (color_le ..)))⟩

theorem wick_represents : (W.rawTest s L).Represents (W.ray s L) :=
  (W.rawTest_live s hL).represents

theorem ray_band : (W.ray s L).Band 0 1 :=
  (W.wick_represents s hL).band (W.rawTest_caps s L)

theorem decode {a : LimitState M.toScaledFamily X} (hc : x.Caps 0 1) (hx : x.Represents a)
    {f : ∀ i, X i → Line (L i)} (hf : M.QuasiAdditive f) :
    LimitState.Map f a (W.ray s L) ↔ W.Wave x (fun i => color s ∘ f i) := by
  rw [LimitState.map_iff hf, ← hx.defect_eq (W.wick_represents s hL) hf]
  exact W.decode_raw s hL hc _

theorem ray_length : (W.ray s L).length = 1 := by
  obtain ⟨B,hb⟩ := W.rawTest_lit s L
  rw [← (W.wick_represents s hL).length_eq]
  refine le_antisymm ?_ ((W.rawTest_wave s L).length hL (W.rawTest_caps s L))
  refine (M.eval_mono (g := fun i => M.r i + B)
    (.of_forall fun i => (hb i).length)).trans_eq ?_
  rw [Scale.eval_add, DigitScale.eval_const, DigitScale.eval_r, add_zero]

theorem ray_le {x : StateFamily M.toScaledFamily (fun i => Line (L i))} {a}
    (hc : x.Caps 0 1) (hx : x.Represents a) :
    W.ray s L ≤ a ↔ W.Wave x (fun _ => color s) :=
  LimitState.map_id_iff.symm.trans (W.decode s hL hc hx .id)

theorem ray_inf : W.ray true L ⊓ W.ray false L = LimitState.anchor _ _ 0 := by
  have hb := W.ray_band true hL
  have hc := W.ray_band false hL
  symm
  apply LimitState.eq_of_length_le (hb.inf hc).lower
  have h := LimitState.valuation (W.ray true L) (W.ray false L)
  rw [W.ray_length _ hL, W.ray_length _ hL] at h
  rw [LimitState.length_anchor, map_zero, zero_mul]
  obtain ⟨x,hx,hd⟩ := (hb.sup hc).exists_rep
  have hh := double_length hL hd ((W.ray_le true hL hd hx).mp le_sup_left)
    ((W.ray_le false hL hd hx).mp le_sup_right)
  rw [hx.length_eq] at hh
  linarith

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
# The decoder on a bus
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable [StateSpace.Facts] [DecodingBounds]
variable (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable (hL : Broad M L)
include hL

theorem bandTest_band : (W.bandTest s L).Band 0 1 :=
  (W.ray_band s hL).relabel (.addEquiv _)

theorem bandTest_length : (W.bandTest s L).length = 1 :=
  (LimitState.length_relabel (.addEquiv _) _).trans (W.ray_length s hL)

theorem bandTest_inf : W.bandTest true L ⊓ W.bandTest false L = LimitState.anchor _ _ 0 := by
  rw [bandTest, bandTest, ← LimitState.relabel_inf (.addEquiv _), W.ray_inf hL,
    LimitState.relabel_anchor (.addEquiv _)]

theorem map_bandTest {X : ι → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    {x : StateFamily M.toScaledFamily X} {a} (hc : x.Caps 0 1) (hx : x.Represents a)
    {f : ∀ i, X i → ComplexDigits (L i) Unit} (hf : M.QuasiAdditive f) :
    LimitState.Map f a (W.bandTest s L) ↔ W.Wave x (fun i y => color s (f i y ())) := by
  rw [bandTest, LimitState.map_to_relabel (.addEquiv _)]
  exact W.decode s hL hc hx ((Scale.QuasiAdditiveEquiv.addEquiv (fun _ => ComplexDigits.unit _)).quasi.comp hf)

variable {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (L i) Unit)}

theorem bandTest_le {a} (hc : x.Caps 0 1) (hx : x.Represents a) :
    W.bandTest s L ≤ a ↔ W.Wave x (fun _ y => color s (y ())) :=
  LimitState.map_id_iff.symm.trans (W.map_bandTest s hL hc hx .id)

theorem bandTest_conj : Register.conj (W.bandTest s L) = W.bandTest (!s) L := by
  apply LimitState.eq_of_length_le
  swap
  · rw [Register.length_conj, W.bandTest_length _ hL, W.bandTest_length _ hL]
  obtain ⟨x,hx,hc⟩ := (W.bandTest_band (!s) hL).exists_rep
  rw [Register.conj, LimitState.relabel_le (.addEquiv _), W.map_bandTest s hL hc hx
    ((Scale.QuasiAdditiveEquiv.addEquiv _).symm.quasi)]
  refine (wave_equiv (W.wave_carry hc (2+2) ?_)).mpr
    ((W.bandTest_le (!s) hL hc hx).mp le_rfl)
  exact .of_forall fun _ _ => ⟨color_bar_mem ..,
    (norm_sub_le ..).trans (add_le_add (color_le ..) (color_le ..))⟩

omit [DecodingBounds] in
theorem edge_length_bus [MatrixAction.LocalBound] (hx : x.Caps 0 1)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    {t : ι → ℂ} (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1)
    (h : W.Wave x (fun i y => t i * color s (y ()))) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ x.length := by
  rw [← StateFamily.length_run (fun _ => (ComplexDigits.unit _).toEquiv)]
  exact edge_length (W := W) (s := s) hL (hx.run _) hb ht
    (h.negligible.congr (.of_forall fun i =>
      ((W.actionFamily i).pay_run (x i) (ComplexDigits.unit _).toEquiv (t i • color s)).symm))

theorem map_high_bandTest {L' : ι → ℕ} (h : L' ≤ L) (h' : Broad M L')
    {a : Register M.toScaledFamily L' Unit} (ha : a.Band 0 1) :
    LimitState.Map (fun i => ComplexDigits.high (h i)) a (W.bandTest s L) ↔ W.bandTest s L' ≤ a := by
  obtain ⟨x,hx,hc⟩ := ha.exists_rep
  have hf : M.QuasiAdditive (fun i => ComplexDigits.high (α := Unit) (h i)) := .of_additive fun _ => map_add _
  rw [W.map_bandTest s hL hc hx hf, W.bandTest_le s h' hc hx]
  simp only [color_eq, ComplexDigits.high_apply, Line.high_apply, Bits.frac_high]

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
