/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Signs/Diamond.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Signs.Defs
import Azurite.Theory.Schanuel.Schanuel.Signs.Maximum
public import Azurite.Theory.Schanuel.Schanuel.Signs.Basic
public import Azurite.Theory.Schanuel.Schanuel.Register.PushPull
public import Azurite.Theory.Schanuel.Schanuel.Register.Blocks
public import Azurite.Theory.Schanuel.Schanuel.Growth.Adjunction
public import Azurite.Theory.Schanuel.Schanuel.Growth.DigitGrading
public import Azurite.Theory.Schanuel.Schanuel.Register.GradeLaws
public import Azurite.Theory.Schanuel.Schanuel.Register.BasisChange
public import Azurite.Theory.Schanuel.Schanuel.Growth.MatrixAction

set_option linter.all false -- as in the upstream build

section

/-!
# Losing bits with a dyadic matrix

If the low `b` bits of `x` are known, that determines
the low `a` bits after applying a rounded matrix
with at most `b-a` dyadic digits in the denominator.
This is literal bit compatibility, not merely up to thin maps.
Used in diamond resolution at fence knots.
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register Growth MovingFlags Filter
open scoped Alphabet

@[expose] def Binary (d : ℕ) (z : ℂ) : Prop :=
  2 ^ d * z.re ∈ (⊥ : Subring ℝ) ∧ 2 ^ d * z.im ∈ (⊥ : Subring ℝ)

namespace Binary

variable {d : ℕ} {z : ℂ}

theorem neg (h : Binary d z) : Binary d (-z) := by simpa [Binary] using h

theorem zero (d) : Binary d 0 := by simp [Binary]
theorem one (d) : Binary d 1 := by
  simp [Binary]
  exact pow_mem (ofNat_mem ..) d

theorem rise_entries (h : Binary d z) (i j) : Binary d (rise z i j) := by
  rcases i with ⟨⟩|⟨⟩ <;> rcases j with ⟨⟩|⟨⟩
  · exact one _
  · exact h
  · exact zero _
  · exact one _

end Binary

variable {a b n : ℕ} {ι α β : Type}

private theorem bits_rd_eq {r s : ℝ} (h : (r - s) / 2^a ∈ (⊥ : Subring ℝ)) :
    Bits.rd a r = Bits.rd a s := by
  obtain ⟨k,hk⟩ := Subring.mem_bot.mp h
  rw [eq_div_iff (by positivity)] at hk
  rw [show r = s + ↑(k * 2 ^ a) by push_cast; linarith,
    Bits.rd, Bits.rd, Int.floor_add_intCast]
  push_cast
  rw [show (2 : Bits a) ^ a = 0 by exact_mod_cast ZMod.natCast_self (2^a), mul_zero, add_zero]

private theorem chip_low (ha : a ≤ b) (hb : b ≤ n)
    [Fintype α] (g : Matrix β α ℝ)
    (hg : ∀ i j, 2 ^ (b-a) * g i j ∈ (⊥ : Subring ℝ))
    (x : Chip n α) (i : β) :
    Bits.low (ha.trans hb) (Chip.round g x i) =
      Bits.low ha (Chip.round g (fun j => Bits.low hb (x j)) i) := by
  rw [Chip.round_apply, Chip.round_apply, Bits.rd, Bits.rd, map_intCast, map_intCast]
  apply bits_rd_eq
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine sum_mem fun j _ => ?_
  let k := (x j).val / 2^b
  have hv : ((x j).val : ℝ) = (Bits.low hb (x j)).val + 2^b * (k:ℝ) := by
    rw [Bits.low_val]
    exact_mod_cast (Nat.mod_add_div _ _).symm
  rw [hv, mul_add, add_sub_cancel_left, show _ / _ = 2^(b-a) * g i j * k by
    rw [pow_sub₀ _ (by norm_num) ha]; ring]
  exact mul_mem (hg i j) (natCast_mem ..)

private theorem bits_low (ha : a ≤ n) (x : ComplexDigits n α) :
    ComplexDigits.bits a α (ComplexDigits.low ha x) = fun i => Bits.low ha (ComplexDigits.bits n α x i) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

theorem low_round_of_binary (ha : a ≤ b) (hb : b ≤ n)
    [Fintype α] (g : Matrix β α ℂ)
    (hg : ∀ i j, Binary (b-a) (g i j))
    (x : ComplexDigits n α) :
    ComplexDigits.low (ha.trans hb) (ComplexDigits.round g x) =
      ComplexDigits.low ha (ComplexDigits.round g (ComplexDigits.low hb x)) := by
  apply (ComplexDigits.bits a β).injective
  rw [bits_low, bits_low, ComplexDigits.bits_round, ComplexDigits.bits_round, bits_low]
  refine funext (chip_low ha hb _ ?_ _)
  rintro (i|i) (j|j)
  · exact (hg i j).1
  · change 2^(b-a) * -(g i j).im ∈ _
    rw [mul_neg]
    exact neg_mem (hg i j).2
  · exact (hg i j).2
  · exact (hg i j).1

open LimitState
variable [StateSpace.Facts] {B : ScaledFamily ι} {a b n : ι → ℕ}

section
variable [Fintype β] [Finite α]

private theorem le_lowBits_pull (ha : a ≤ n)
    {g : Matrix β α (UltraGerm B.U ℂ)} (hq : B.QuasiAdditive (q n g))
    {x : Register B n β} {y : Register B a α} :
    y ≤ lowBits a (pull g x) ↔
      Map (fun i z => ComplexDigits.low (ha i) (q n g i z)) x y ∧ y ≤ anchor B _ 1 := by
  rw [le_lowBits ha, pull, map_from_forward hq, ← le_lowBits ha, lowBits_anchor ha]

theorem lowBits_pull_of_binary (ha : a ≤ b) (hb : b ≤ n)
    {g : ι → Matrix β α ℂ}
    (hg : ∀ᶠ i in B.U, ∀ j k, Binary (b i - a i) (g i j k))
    (hq : B.QuasiAdditive (q n (matrixGerm B.U g))) (hq' : B.QuasiAdditive (q b (matrixGerm B.U g)))
    (x : Register B n β) :
    lowBits a (pull (matrixGerm B.U g) x) =
      lowBits a (pull (matrixGerm B.U g) (lowBits b x)) := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_lowBits_pull (ha.trans hb) hq, le_lowBits_pull ha hq', map_lowBits hb]
  refine and_congr_left' (map_near (.of_eventually ?_))
  filter_upwards [q_flicker B.U n g, q_flicker B.U b g, hg] with i h h' hg
  intro z
  rw [h, h']
  exact low_round_of_binary (ha i) (hb i) _ (fun j k => hg k j) z

end

end OAI.NumberTheory.Transcendence.Schanuel.Signs
end

end

section

/-!
# Crossing bound by testing coincident dyadic slopes

A macroscopic two-point inequality. Use two discs, one depending
positively on the parameter, the other negatively, that cross slopes on
a vertical fence. At the center, the parameters are distinct.
At tiny-scale knots around the fence we see the same slope on both
discs to high precision. In fact we can use a dyadic approximation
with controlled common denominator there.
-/

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Growth LimitState MovingFlags Metric Real Filter
open scoped Alphabet

variable {ι : Type}

private theorem count (M : DigitScale ι) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in M.U, M.k i ^ 2 ≤ (2:ℝ) ^ (cut M (c+6) i - cut M c i) := by
  filter_upwards [cut_eventually M c, cut_eventually M (c+6),
    M.K.log.grows.eventually (eventually_ge_atTop 1)] with i e e' hr
  have hc' := Nat.ceil_lt_add_one (mul_nonneg hc (M.r_pos i).le)
  have hb := Nat.le_ceil ((c+6)*M.r i)
  rw [← log_le_log_iff (by have := M.k_pos i; positivity) (by positivity),
    log_pow, log_pow, Nat.cast_sub (cut_mono M (by linarith : c ≤ c+6) i),
    e', e, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub, Nat.cast_ofNat]
  change 2 * M.r i ≤ _
  change 1 ≤ M.r i at hr
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

open Fence

private theorem knot_binary {d : ℕ} (hd : d ≠ 0) (j : ℕ) :
    Binary d (knot (2^d) j) := by
  obtain _|d := d
  · exact (hd rfl).elim
  rw [Binary, re_knot, im_knot, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity), pow_succ, mul_assoc, mul_one_div, div_self (by norm_num),
    mul_one]
  exact ⟨pow_mem (ofNat_mem ..) _, natCast_mem ..⟩

private theorem fence_flip (z : ℂ) (n j : ℕ) :
    ‖star (1 - z) - knot n j‖ = ‖z - knot n j‖ := by
  rw [show star (1 - z) - knot n j = - star (z - knot n j) by
    apply Complex.ext <;> simp <;> ring, norm_neg, norm_star]

variable {M : DigitScale ι}

private theorem tiny_of_close {z w : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ᶠ i in M.U, M.k i ^ 2 ≤ (n i : ℝ))
    (h : ∀ i, ‖z i - w i‖ ≤ exp (-(n i : ℝ))) :
    M.K.Tiny (seqGerm M.U z - seqGerm M.U w) := by
  apply (M.K.tiny_seqGerm (fun i => z i - w i)).mpr
  intro c _
  filter_upwards [hn, M.K.grows.eventually (eventually_ge_atTop c)] with i hi hi'
  exact (h i).trans (exp_le_exp.mpr (by
    change _ ≤ - c * M.k i
    change c ≤ M.k i at hi'
    nlinarith [M.k_pos i]))

variable [StateSpace.Facts] {X : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

/--
Fence principle. `F` accepts a holomorphic slope; `G` an
antiholomorphic slope. Both ignore tiny changes in slope.
To bound D between the values at 0 and 1, suffice:
* overall bound by some finite value;
* target bound when slopes coincide and are dyadic of limited denominator.

Outputs the ε-weakened inequality since an arbitrary RealGerm target bound
needn't be trimmed.
-/
public theorem crossing {c : ℝ} (hc : 0 ≤ c)
    (F G : UltraGerm M.U ℂ → LimitState M.toScaledFamily X)
    (hF : ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
      (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
      Disc (fun z => F (seqGerm M.U fun i => f i (z i))))
    (hG : ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
      (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
      Disc (fun z => G (seqGerm M.U fun i => star (f i (z i)))))
    (tF : ∀ z w, M.K.log.Sub z → M.K.log.Sub w → M.K.Tiny (z-w) → F z = F w)
    (tG : ∀ z w, M.K.log.Sub z → M.K.log.Sub w → M.K.Tiny (z-w) → G z = G w)
    {Y : RealGerm M.U}
    (global : ∃ C : ℝ, ∀ z w, M.K.log.Sub z → M.K.log.Sub w →
      D (F z) (G w) ≤ algebraMap ℝ _ C)
    (match_bound : ∀ z : ι → ℂ, M.K.log.Sub (seqGerm M.U z) →
      (∀ᶠ i in M.U, Binary (cut M (c+6) i - cut M c i) (z i)) →
      D (F (seqGerm M.U z)) (G (seqGerm M.U z)) ≤ Y) :
    ∀ ε > (0 : ℝ), D (F 0) (G 1) ≤ Y + algebraMap ℝ _ ε := by
  obtain ⟨C, hC⟩ := global
  apply estimate_end ⟨C, le_rfl⟩
  intro L hL
  let R := 2 + exp L
  let f (_ : ι) (z : ℂ) := (R:ℂ) * z
  let g (i : ι) (z : ℂ) := 1 - f i z
  have hf i z (h : ‖z‖ ≤ 1) : ‖f i z‖ ≤ ‖(R:ℂ)‖ := by
    simp only [f, norm_mul]
    exact mul_le_of_le_one_right (by positivity) h
  have hg i z (h : ‖z‖ ≤ 1) : ‖g i z‖ ≤ ‖(1:ℂ)‖ + ‖(R:ℂ)‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hf i z h))
  have df := hF f (fun _ => (differentiable_const _ |>.mul differentiable_id).diffContOnCl) ⟨_,hf⟩
  have dg := hG g (fun _ => diffContOnCl_const.sub
    ((differentiable_const _ |>.mul differentiable_id).diffContOnCl))
    ⟨_,hg⟩
  have sf := small_slope M (f := f) ⟨_,hf⟩
  have sg := small_star_slope M (f := g) ⟨_,hg⟩
  let n i := 2 ^ (cut M (c+6) i - cut M c i)
  have hn : ∀ᶠ i in M.U, M.k i ^ 2 ≤ (n i : ℝ) := by simpa [n] using count M hc
  refine estimate_subharmonicProfile (n := n) (fun i => pow_pos (by decide) _) hL (show 2 + exp L ≤ R from le_rfl)
    (df.subharmonicProfile_D dg) ?_ (fun z => ⟨D_nonneg .., hC _ _ (sf z) (sg z)⟩) ?_
  · simp only [f,g, mul_zero, sub_zero, star_one]
    rfl
  intro z j hj hj'
  let w i := knot (n i) (j i)
  have sw : M.K.log.Sub (seqGerm M.U w) :=
    M.K.log.sub_of_bounded 2 (.of_forall fun i => norm_knot (hj i))
  rw [tF _ _ (sf z) sw (tiny_of_close hn hj'),
      tG _ _ (sg z) sw (tiny_of_close hn (fun i => (fence_flip _ _ _).trans_le (hj' i)))]
  apply match_bound w sw
  filter_upwards [count M hc] with i hi
  refine knot_binary ?_ _
  intro e
  rw [e, pow_zero] at hi
  have : 2 ≤ M.k i := M.two_le i
  nlinarith

end OAI.NumberTheory.Transcendence.Schanuel.Signs

end

section

/-!
# Graph opening

Taking a join with a graph opens the window along the scalar slope.
This determines defects and activity exactly.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register MovingFlags Growth LimitState Filter
open scoped Alphabet

variable {ι : Type}
variable [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι}

local notation "Ω" => UltraGerm M.U ℂ
local notation "Two" => Unit ⊕ Unit
local notation "sl" z => (z • (1 : Matrix Unit Unit Ω))

variable {n : ι → ℕ}
variable {x y a b : Register M.toScaledFamily n Unit} {z w : UltraGerm M.U ℂ}

omit [StateSpace.Facts] [DigitScale.Facts] in
theorem small_sl (hz : M.K.log.Sub z) : M.Small (z • (1 : Matrix Unit Unit Ω)) := by
  rintro ⟨⟩ ⟨⟩
  simpa using hz

theorem band_graph (hx : Band 0 1 x) (hy : Band 0 1 y) (z : Ω) : Band 0 1 (graph x y z) :=
  band_push _ (band_pair.mpr ⟨hx,hy⟩)

theorem graph_mono (hx : x ≤ a) (hy : y ≤ b) (z : Ω) : graph x y z ≤ graph a b z :=
  push_mono _ (pair_mono hx hy)

theorem graph_conj (x y : Register M.toScaledFamily n Unit) (z : Ω) :
    conj (graph x y z) = graph (conj x) (conj y) (germConj M.U z) := by
  rw [graph, graph, conj_push, map_rise, conj_pair]

theorem arrow_rise :
    Arrow (rise z) (pair x y) (pair a b) ↔ x ≤ a ∧ Arrow (sl z) y a ∧ y ≤ b := by
  rw [arrow_from_pair, arrow_to_pair_aux (M.quasi_q ..), arrow_to_pair_aux (M.quasi_q ..),
    rise_fromBlocks]
  change (Arrow 1 x a ∧ Arrow 0 x b) ∧ Arrow (sl z) y a ∧ Arrow 1 y b ↔ _
  simp

theorem graph_le (hx : x ≤ a) (hy : y ≤ b) (ha : Band 0 1 a) (hb : Band 0 1 b)
    (hz : Arrow (sl z) y a) :
    graph x y z ≤ pair a b :=
  (arrow_rise.mpr ⟨hx,hz,hy⟩).push_le (band_pair.mpr ⟨ha,hb⟩).lower

private theorem lower (hx : Band 0 1 x) (hy : Band 0 1 y)
    (k : Register M.toScaledFamily n Two) (hp : pair x y ≤ k) (hg : graph a y z ≤ k)
    (hz : M.K.log.Sub z) :
    pair (x ⊔ a ⊔ push (sl z) y) y ≤ k := by
  have hk := (band_pair.mpr ⟨hx,hy⟩).lower.trans hp
  obtain ⟨hx', hy'⟩ := arrow_from_pair.mp (arrow_one.mpr hp)
  obtain ⟨ha', hf'⟩ := arrow_from_pair.mp ((push_le hk).mp hg)
  let l := (1 : Matrix Two Two Ω).submatrix id Sum.inl
  have hl : M.Small l := by
    rintro (_|_) ⟨⟩
    · exact M.K.log.sub_one
    · exact M.K.log.good_zero
  have same : (rise z).submatrix id Sum.inl = l := by
    ext (_|_) _ <;> rfl
  have same' : l * (sl z) = (rise z).submatrix id Sum.inr -
      (1 : Matrix Two Two Ω).submatrix id Sum.inr := by
    ext (i|i) j <;> cases i <;> cases j <;> simp [l, Matrix.mul_apply, rise, Matrix.one_apply]
  rw [same] at ha'
  rw [← arrow_one, arrow_from_pair]
  refine ⟨?_,hy'⟩
  have hw : Arrow l (push (sl z) y) k :=
    (arrow_from_push (small_sl hz) hl hk).mpr (by rw [same']; exact hf'.sub hy')
  simpa only [sup_idem] using (hx'.sup ha').sup hw

/-- The opening formula: joining an edge product with a graph. -/
theorem opening (hx : Band 0 1 x) (ha : Band 0 1 a) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) :
    pair x y ⊔ graph a y z = pair (x ⊔ a ⊔ push (sl z) y) y :=
  le_antisymm
    (sup_le (pair_mono (le_sup_left.trans le_sup_left) le_rfl)
      (graph_le (le_sup_right.trans le_sup_left) le_rfl
        ((hx.sup ha).sup (band_push _ hy)) hy
        ((arrow_push _ y).weaken le_rfl le_sup_right)))
    (lower hx hy _ le_sup_left le_sup_right hz)

/-- Activity as a D-test within the edge packet. -/
theorem D_graph_pair (hx : Band 0 1 x) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) :
    D (graph x y z) (pair x y) = active x y z := by
  rw [D_via_sup, sup_comm, opening hx hx hy hz, sup_idem,
    length_pair, length_pair, active, D_via_sup, sup_comm]
  ring

theorem active_swap (hx : Band 0 1 x) (hy : Band 0 1 y)
    (mx : Maxwell M x) (my : Maxwell M y) (hz : M.K.log.Sub z) :
    active (x ⊓ y) y z = active x (x ⊔ y) z := by
  have ax := (mx z hz).push_le hx.lower
  have ay := (my z hz).push_le hy.lower
  rw [active, active, D_inf_right_of_le ay]
  have e : push (sl z) (x ⊔ y) = push (sl z) x ⊔ push (sl z) y :=
    back_sup (M.quasi_q ..) _ _ _
  rw [e, sup_comm, D_sup_left_of_le ax]

theorem graph_zero (hx : Band 0 1 x) (hy : Band 0 1 y) : graph x y 0 = pair x y := by
  rw [graph, rise_zero]
  exact push_one (band_pair.mpr ⟨hx,hy⟩).lower

omit [DigitScale.Facts] in
theorem diamond_of_crossing {x y a : FullRegister M Unit}
    (hx : x ≤ a) (hy : y ≤ a) (rx : Resolved x a)
    {c : ℝ}
    (cross : ∀ ε > (0:ℝ), D a y ≤
      D (lowBits (cut M c) x) (lowBits (cut M c) y) + algebraMap ℝ _ ε) :
    x ⊔ y = a ∧ Resolved (x ⊓ y) a := by
  let X := lowBits (cut M c) x
  let Y := lowBits (cut M c) y
  have hc : D a y ≤ D X Y := by
    rw [← a.represents.D_eq y.represents, ← X.represents.D_eq Y.represents]
    apply trim_gap
    intro ε he
    exact (a.represents.D_eq y.represents).trans_le ((cross ε he).trans
      (add_le_add (X.represents.D_eq Y.represents).ge le_rfl))
  have hl : D X Y ≤ D x y := D_lowBits (cut_le M _) x y
  constructor
  · apply eq_of_length_le (sup_le hx hy)
    have h := hc.trans hl
    rw [D_of_le hy, D_via_sup] at h
    exact (sub_le_sub_iff_right _).mp h
  · refine Resolved.trans ?_ rx inf_le_left hx
    refine ⟨c, ?_⟩
    rw [lowBits_inf (cut_le M _), inf_comm, inf_comm x y,
      D_inf_right_of_le le_rfl, D_inf_right_of_le le_rfl]
    exact le_antisymm hl ((D_mono_left hx y).trans hc)

end OAI.NumberTheory.Transcendence.Schanuel.Signs
end
end

end

/-!
# Signed diamonds

A corner of opposite-signed intervals closes up (top = join), and
resolution is propagated across the corner. This combines the G7
barrier with exact arithmetic of dyadic widening.

Also sign propagation through taking meets.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register MovingFlags Growth LimitState Filter
open scoped Alphabet

variable {ι : Type}
variable [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι}

local notation "Ω" => UltraGerm M.U ℂ
local notation "sl" z => (z • (1 : Matrix Unit Unit Ω))

variable {z w : UltraGerm M.U ℂ}

section

variable {n : ι → ℕ} {x y a b : Register M.toScaledFamily n Unit}

theorem length_graph (hx : Band 0 1 x) (hy : Band 0 1 y) (hz : M.K.log.Sub z) :
    length (graph x y z) = length x + length y :=
  (length_push (gl_rise hz) (band_pair.mpr ⟨hx,hy⟩).lower).trans (length_pair ..)

theorem graph_pull (hx : Band 0 1 x) (hy : Band 0 1 y) (hz : M.K.log.Sub z) :
    graph x y z = pull (rise (-z)) (pair x y) :=
  push_eq_pull (gl_rise hz) (band_pair.mpr ⟨hx,hy⟩)

theorem graph_self (hx : Band 0 1 x) (mx : Maxwell M x) (hz : M.K.log.Sub z) :
    graph x x z = pair x x :=
  eq_of_length_le (graph_le le_rfl le_rfl hx hx (mx z hz))
    (by rw [length_graph hx hx hz, length_pair])

theorem graph_between (hx : Band 0 1 x) (hy : Band 0 1 y)
    (mx : Maxwell M x) (my : Maxwell M y)
    (hxy : x ≤ y) (hz : M.K.log.Sub z) :
    graph x y z ∈ Set.Icc (pair x x) (pair y y) := by
  rw [← graph_self hx mx hz, ← graph_self hy my hz]
  exact ⟨graph_mono le_rfl hxy _, graph_mono hxy le_rfl _⟩

/-- Fixed point graph for slopes not witnessed. -/
theorem graph_constant (hx : Band 0 1 x) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) (h : Arrow (sl z) y x) : graph x y z = pair x y :=
  eq_of_length_le (graph_le le_rfl le_rfl hx hy h) (by rw [length_graph hx hy hz, length_pair])

theorem graph_inf (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (hb : Band 0 1 b) (hz : M.K.log.Sub z) :
    graph (x ⊓ a) (y ⊓ b) z = graph x y z ⊓ graph a b z := by
  rw [graph_pull (hx.inf ha) (hy.inf hb) hz,
    graph_pull hx hy hz, graph_pull ha hb hz, pair_inf]
  exact forward_inf (M.quasi_q ..) _ _ _

theorem clouded_graph (hx : Band 0 1 x) (hy : Band 0 1 y)
    (f : ι → ℂ → ℂ) (hf : ∀ i, ContinuousOn (f i) (Metric.closedBall 0 1)) :
    HasContinuousRep (fun z : ι → ClosedUnitDisc => graph x y (seqGerm M.U fun i => f i (z i))) := by
  simp_rw [graph, ← flicker_rise]
  exact (HasContinuousRep.const (band_pair.mpr ⟨hx,hy⟩)).push_vary
    (g := fun i (z : ClosedUnitDisc) => rise (f i z)) (.of_forall fun i => continuous_rise.comp (hf i).domRestrict)

theorem Pos.self (hx : Band 0 1 x) (mx : Maxwell M x) : Pos x x := by
  intro f _ hf
  simp_rw [fun z => graph_self hx mx (small_slope M hf z)]
  exact .const (band_pair.mpr ⟨hx,hx⟩)

theorem Pos.inf (px : Pos x y) (pa : Pos a b) (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (hb : Band 0 1 b) :
    Pos (x ⊓ a) (y ⊓ b) := by
  intro f hd hf
  refine SuperDisc.disc ?_ (fun z =>
    length_graph (hx.inf ha) (hy.inf hb) (small_slope M hf z))
  simp_rw [fun z => graph_inf hx hy ha hb (small_slope M hf z)]
  exact (px f hd hf).superDisc.inf (pa f hd hf).superDisc

theorem Pos.swap (px : Pos x a) (hx : Band 0 1 x) (ha : Band 0 1 a)
    (hy : Band 0 1 y) (my : Maxwell M y) (le : y ≤ a) : Pos (x ⊓ y) y := by
  simpa only [inf_eq_right.mpr le] using px.inf (.self hy my) hx ha hy hy

theorem Pos.conj (h : Pos x y) : Minus (Register.conj x) (Register.conj y) := by
  intro f hd hf
  change Disc (fun z => graph _ _ (germConj M.U (seqGerm M.U fun i => f i (z i))))
  simp_rw [← graph_conj]
  exact (h f hd hf).relabel (.addEquiv _)

/-! ## The two crossings -/

private theorem center (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (lx : x ≤ a) (ly : y ≤ a) :
    D (pair x a) (graph y a 1) = D a y := by
  have push1 : push (sl (1 : Ω)) a = a := by rw [one_smul, push_one ha.lower]
  rw [D_via_sup, opening hx hy ha M.K.log.sub_one, push1,
    sup_eq_right.mpr (sup_le lx ly), length_pair,
    length_graph hy ha M.K.log.sub_one, D_of_le ly]
  ring

variable {m p : ι → ℕ}

private theorem widen (hx : Band 0 1 x) (hy : Band 0 1 y)
    (e : p ≤ m) (h : m ≤ n)
    (f : ι → ℂ) (hf : M.K.log.Sub (seqGerm M.U f))
    (hb : ∀ᶠ i in M.U, Binary (m i - p i) (f i)) :
    lowBits p (graph x y (seqGerm M.U f)) =
      lowBits p (graph (lowBits m x) (lowBits m y) (seqGerm M.U f)) := by
  have hz : matrixGerm M.U (fun i => rise (-f i)) = rise (-seqGerm M.U f) :=
    flicker_rise M.U _
  rw [graph_pull hx hy hf, graph_pull (hx.lowBits h) (hy.lowBits h) hf, ← hz, ← lowBits_pair h]
  exact lowBits_pull_of_binary e h (hb.mono fun _ hi => hi.neg.rise_entries)
    (M.quasi_q ..) (M.quasi_q ..) _

private theorem matched (hx : Band 0 1 x) (hy : Band 0 1 y) (ha : Band 0 1 a)
    (e : p ≤ m) (h : m ≤ n)
    (f : ι → ℂ) (hf : M.K.log.Sub (seqGerm M.U f))
    (hb : ∀ᶠ i in M.U, Binary (m i - p i) (f i)) :
    D (lowBits p (graph x a (seqGerm M.U f))) (lowBits p (graph y a (seqGerm M.U f))) ≤
      D (lowBits m x) (lowBits m y) := by
  rw [widen hx ha e h f hf hb, widen hy ha e h f hf hb]
  exact (D_lowBits e ..).trans ((D_push ..).trans (by rw [D_pair, D_self, add_zero]))

private theorem center_low (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (lx : x ≤ a) (ly : y ≤ a) (e : p ≤ n) :
    D (lowBits p (graph x a 0)) (lowBits p (graph y a 1)) =
      D (lowBits p a) (lowBits p y) := by
  have hy' : lowBits p (graph y a 1) = graph (lowBits p y) (lowBits p a) 1 :=
    (widen hy ha le_rfl e (fun _ => 1) M.K.log.sub_one
      (.of_forall fun _ => Binary.one _)).trans (lowBits_self _)
  rw [graph_zero hx ha, lowBits_pair e, hy']
  exact center (hx.lowBits e) (hy.lowBits e) (ha.lowBits e)
    (lowBits_mono e lx) (lowBits_mono e ly)

private theorem discContraction (hx : Band 0 1 x) (ha : Band 0 1 a)
    (mx : Maxwell M x) (ma : Maxwell M a) (lx : x ≤ a)
    (e : p ≤ n) (h : D (lowBits p a) (lowBits p x) = D a x)
    {f : (ι → ClosedUnitDisc) → Ω} (hf : Disc (fun w => graph x a (f w)))
    (hf' : ∀ w, M.K.log.Sub (f w)) :
    Disc (fun w => lowBits p (graph x a (f w))) := by
  rw [D_of_le lx, D_of_le (lowBits_mono e lx)] at h
  refine (discContraction_lowBits e).disc ?_ hf (fun w => graph_between hx ha mx ma lx (hf' w))
  rw [lowBits_pair e, lowBits_pair e, length_pair, length_pair, length_pair, length_pair]
  linear_combination 2 * h

end

variable {x y a : FullRegister M Unit}

theorem graph_tiny (hx : FullRegister.Tight x) (hy : FullRegister.Tight y)
    (hz : M.K.log.Sub z) (hw : M.K.log.Sub w) (ht : M.K.Tiny (z-w)) :
    graph x y z = graph x y w := by
  have g := graph_constant hx.band hy.band (hz.sub hw) (FullRegister.arrow_tiny hy hx (by rintro ⟨⟩ ⟨⟩; simpa using ht))
  have eq : rise z = rise w * rise (z-w) := by rw [rise_mul, add_sub_cancel]
  rw [graph, eq, push_mul (small_rise hw) (small_rise (hz.sub hw)), ← graph, g, graph]

omit [DigitScale.Facts] in
theorem Resolved.conj {α : Type} [Finite α] {x y : FullRegister M α} (h : Resolved x y) :
    Resolved (Register.conj x) (Register.conj y) :=
  h.imp fun c hc => by rwa [lowBits_conj (cut_le M _), lowBits_conj (cut_le M _), D_conj, D_conj]

/-- Corner closure for tight intervals of opposite signs. -/
theorem corner
    (tx : FullRegister.Tight x) (ty : FullRegister.Tight y) (ta : FullRegister.Tight a)
    (mx : Maxwell M x) (my : Maxwell M y) (ma : Maxwell M a)
    (lx : x ≤ a) (ly : y ≤ a)
    (px : Pos x a) (ny : Minus y a)
    (rx : Resolved x a) (ry : Resolved y a)
    (fin : ∃ C : ℝ, D a y ≤ algebraMap ℝ _ C) :
    x ⊔ y = a ∧ Resolved (x ⊓ y) a := by
  have hx := tx.band
  have hy := ty.band
  have ha := ta.band
  obtain ⟨c, hc, ex, ey⟩ := ((eventually_ge_atTop 0).and (rx.eventually.and ry.eventually)).exists
  apply diamond_of_crossing lx ly rx (c := c+6)
  have e := cut_le M c
  rw [← ey, ← center_low hx hy ha lx ly e]
  refine crossing hc (fun z => lowBits _ (graph x a z)) (fun z => lowBits _ (graph y a z))
    (fun f hd hf => discContraction hx ha mx ma lx e ex (px f hd hf) (small_slope M hf))
    (fun f hd hf => discContraction hy ha my ma ly e ey (ny f hd hf) (small_star_slope M hf))
    (fun _ _ hz hw ht => congrArg _ (graph_tiny tx ta hz hw ht))
    (fun _ _ hz hw ht => congrArg _ (graph_tiny ty ta hz hw ht)) ?_
    (matched hx hy ha (cut_mono M (by linarith)) (cut_le M _))
  refine fin.imp fun _ h z w hz hw => (D_lowBits e ..).trans ?_
  have e₁ := (graph_between hx ha mx ma lx hz).2
  have e₂ := (graph_between hy ha my ma ly hw).2
  refine (D_mono_left e₁ _).trans (le_trans ?_ h)
  rw [D_of_le e₂, length_pair, length_graph hy ha hw, D_of_le ly, add_sub_add_right_eq_sub]

end OAI.NumberTheory.Transcendence.Schanuel.Signs
