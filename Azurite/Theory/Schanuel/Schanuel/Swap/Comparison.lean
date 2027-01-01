/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Swap/Comparison.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Swap.Criterion
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Pattern
import Azurite.Theory.Schanuel.Schanuel.Presentation.Permutation
public import Azurite.Theory.Schanuel.Schanuel.Register.Digits
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Record
public import Azurite.Theory.Schanuel.Schanuel.Register.Step
public import Azurite.Theory.Schanuel.Schanuel.Growth.Contractions

set_option linter.all false -- as in the upstream build

section

/-!
# Reference states for a split band
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter Calibration

variable (p : Plan) (X : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Alphabet (X n)]
    (Lo Hi : ℕ → Type)
    [∀ n, Alphabet (Lo n)] [∀ n, Alphabet (Hi n)]
    (e : ∀ n, Lo n × Hi n ≃ X n)

def bandLamp : Lamp (bandRack X) where
  hi := p.block Hi
  lo := p.block Lo
  perm n b :=
    let P := p.pattern n
    (Equiv.prodComm _ _).trans <|
      (P.zipEquiv (Lo n) (Hi n) b).trans <|
      (P.embedEquiv (e n) b).trans (p.readLabel X n b)
  temp := p.K

lemma bandLamp_valid (h : p.Sized (bandRack X)) : (bandLamp p X Lo Hi e).Valid p where
  sized := h
  dy_hi := Eventually.of_forall fun n => (p.warm_block Hi n).dyadic
  dy_lo := Eventually.of_forall fun n => (p.warm_block Lo n).dyadic
  small := ⟨1, Eventually.of_forall fun n => ⟨(p.K_pos n).le, (one_mul _).symm.le⟩⟩

variable (n : ℕ) (E : ThermalSystem (p.sky n))
local notation "L" => bandLamp p X Lo Hi e
local notation "P" => p.pattern n

private lemma bandLamp_perm :
    MatrixIso.perm ((L).perm n) =
      swapG ⨟ (P).zip (Lo n) (Hi n) ⨟ (P).embed (e n) ⨟ p.readout X n := by
  unfold Pattern.zip Pattern.embed Plan.readout
  rw [MatrixIso.perm_swapG, MatrixIso.perm_seq, MatrixIso.perm_seq, MatrixIso.perm_seq]
  rfl

lemma bandLamp_on :
    (L).on p n E =
      run (p.readout X n) (run ((P).embed (e n)) (run ((P).zip (Lo n) (Hi n))
        (StateLimit.pure E ((P).ghz E (Lo n) 0 0) ⊠ StateLimit.pure E ((P).ghz E (Hi n) 0 1)))) := by
  symm
  rw [← run_seq, ← run_seq, ← run_swap, ← run_seq,
    Lamp.on, bulb, StateLimit.pure_run, StateLimit.pure_pack, bandLamp_perm]
  simp only [Pattern.ghz, mul_zero, mul_one, E.ghz_zero]
  rfl

lemma bandLamp_dist_sq :
    dist ((L).on p n E) (StateLimit.cold E _) ^ 2 * Real.log (p.K n) = width (Hi n) := by
  rw [Lamp.on, StateLimit.cold, StateLimit.dist_pure, bulb,
    ← E.run_cold ((L).perm n), ← E.pack_cold, dist_run, dist_pack_right]
  simpa [Pattern.ghz, E.ghz_zero] using! (P).dist_ghz_sq E (Hi n) zero_le_one (le_refl 0)

end OAI.NumberTheory.Transcendence.Schanuel.Swap
end
end

end

section

/-!
# Splitting binary digits at a threshold
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Calibration

variable (p : Plan) (b s : ℕ → ℕ) (α : Type) [Fintype α] [DecidableEq α]

def busLamp : Lamp (bandRack (fun n => ComplexDigits (b n) α)) :=
  bandLamp p _ (fun n => ComplexDigits (min (s n) (b n)) α) (fun n => ComplexDigits (b n - s n) α)
    (fun n => (ComplexDigits.chart _ _ (by omega) α).symm)

lemma busLamp_valid (h : p.Sized (bandRack (fun n => ComplexDigits (b n) α))) :
    (busLamp p b s α).Valid p :=
  bandLamp_valid _ _ _ _ _ h

lemma busLamp_dist_sq (n : ℕ) (E : ThermalSystem (p.sky n)) :
    dist ((busLamp p b s α).on p n E) (StateLimit.cold E _) ^ 2 * Real.log (p.K n) =
      width (ComplexDigits (b n - s n) α) :=
  bandLamp_dist_sq ..

end OAI.NumberTheory.Transcendence.Schanuel.Swap
end
end

end

/-!
# Comparing reference states before and after relabeling

The scaled cost of aligning the representatives and correcting the carry
errors tends to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet Topology

namespace Growth.StateFamily

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    {x : StateFamily B X} {a : LimitState B X} {y : StateFamily B Y} {e : ∀ i, X i ≃ Y i}

lemma Represents.tendsto_carry_cost (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e)
    (hy : y.Represents (LimitState.relabel e a)) (C : ℝ) :
    Tendsto (fun i => √(B.weight i) * (dist (Circuit.run (e i) (x i)) (y i) +
      C * √(width ↥(Set.range fun p : X i × X i =>
        e i (p.1+p.2) - e i p.1 - e i p.2)))) B.U (𝓝 0) := by
  have hd := (B.eval_eq_zero_iff.mp (hx.close_run he hy)).sqrt
  have ht := (B.eval_eq_zero_iff.mp he.quasi.thin.eval).sqrt
  have h := hd.add (ht.const_mul C)
  rw [Real.sqrt_zero, mul_zero, add_zero] at h
  refine h.congr fun i => ?_
  rw [Real.sqrt_mul (B.nonneg i), Real.sqrt_sq dist_nonneg, Real.sqrt_mul (B.nonneg i),
    mul_add, mul_left_comm C]
  simp [sub_sub, width, StateFamily.run, Set.ncard]

end Growth.StateFamily

open Calibration

variable {p : Plan} (f : SelectedScales p) {E : ∀ i, ThermalSystem (p.sky (f.n i))}
    {A : f.I → StateSpace} {B : f.I → Broadcast}
    (T : ∀ i, Transmission (E i) (p.pattern (f.n i)) (B i) (A i))
    [StateSpace.Facts] [Recenter.Laws]
local notation "mb" => (Growth.ScaledFamily.mk f.scale A)

namespace Growth.StateFamily

lemma Represents.tendsto_record {X Y : f.I → Type}
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    {x : StateFamily mb X} {a : LimitState mb X} {y : StateFamily mb Y} {e : ∀ i, X i ≃ Y i}
    (hx : x.Represents a) (he : (mb).QuasiAdditiveEquiv e) (hy : y.Represents (LimitState.relabel e a))
    {u : ℝ} (cx : Caps 0 u x) (cy : Caps 0 u y) :
    Tendsto (fun i => dist
      (Circuit.run ((p.pattern (f.n i)).embed (e i)) ((T i).record (x i)))
      ((T i).record (y i))) f.V (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (hx.tendsto_carry_cost he hy (2*u))
  filter_upwards [cx,cy] with i xi yi
  have h := (T i).dist_run_record_le xi yi (e i)
  rw [Real.sqrt_inv, ← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.sqrt_pos.2 (p.log_K_pos _))).mpr h

end Growth.StateFamily

namespace Swap
open Circuit Growth

lemma bandLamp_record (X : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
    (Lo Hi : ℕ → Type)
    [∀ n, Alphabet (Lo n)] [∀ n, AddCommGroup (Lo n)]
    [∀ n, Alphabet (Hi n)] [∀ n, AddCommGroup (Hi n)]
    (e : ∀ n, Lo n × Hi n ≃ X n)
    (he : (mb).QuasiAdditiveEquiv (fun i => e (f.n i)))
    {x : StateFamily mb (fun i => X (f.n i))}
    (cx : StateFamily.Caps 0 1 x)
    (hx : x.Represents (LimitState.relabel (fun i => e (f.n i))
      (LimitState.pack (LimitState.anchor _ _ 0) (LimitState.anchor _ _ 1)))) :
    Tendsto (fun i => dist ((bandLamp p X Lo Hi e).on p (f.n i) (E i))
      (run (p.readout X (f.n i)) ((T i).record (x i)))) f.V (𝓝 0) := by
  have h := StateFamily.Represents.tendsto_record f T
    ((StateFamily.represents_anchor mb _ 0).pack (StateFamily.represents_anchor mb _ 1)) he hx
    ((StateFamily.caps_anchor mb _ le_rfl zero_le_one).pack (StateFamily.caps_anchor mb _ zero_le_one le_rfl))
    cx
  refine h.congr fun i => ?_
  rw [bandLamp_on, dist_run]
  dsimp only [StateFamily.pack, StateFamily.anchor]
  rw [(T i).record_pack (StateSpace.caps_anchor _ le_rfl zero_le_one)
    (StateSpace.caps_anchor _ zero_le_one le_rfl), (T i).record_anchor _ le_rfl,
    (T i).record_anchor _ zero_le_one]

lemma busLamp_record [DigitScale.Facts] (b s : ℕ → ℕ) (α : Type) [Fintype α] [DecidableEq α]
    {x : StateFamily mb (fun i => ComplexDigits (b (f.n i)) α)}
    (cx : StateFamily.Caps 0 1 x)
    (hx : x.Represents (Register.step mb _ α (fun i => s (f.n i)))) :
    Tendsto (fun i => dist ((busLamp p b s α).on p (f.n i) (E i))
      (run (p.readout (fun n => ComplexDigits (b n) α) (f.n i)) ((T i).record (x i)))) f.V (𝓝 0) := by
  -- Use a dummy depth for digit lemmas.
  let M : DigitScale f.I := {
    toScaledFamily := mb
    K := ⟨_, f.K_grows⟩
    two_le i := p.two_le_K _
    weight_eq _ := rfl
    N i := ⌈(p.K (f.n i))^2⌉₊
    deep c := (f.K_grows.eventually (eventually_ge_atTop c)).mono fun i hi =>
      (mul_le_mul_of_nonneg_right hi (p.K_pos (f.n i)).le).trans
        ((sq _).ge.trans (Nat.le_ceil _))
  }
  have split (n) : b n = min (s n) (b n) + (b n - s n) := by omega
  have he := M.qiso_chart (fun i => b (f.n i)) (fun i => min (s (f.n i)) (b (f.n i)))
    (fun i => b (f.n i) - s (f.n i)) (fun i => split (f.n i)) α
  refine bandLamp_record f T _ _ _ (fun n => (ComplexDigits.chart _ _ (split n) α).symm) he.symm cx ?_
  rw [← Register.step_split M α (fun i => split (f.n i)), LimitState.relabel_symm_cancel he,
    Register.step_min]
  exact hx

end Swap
end OAI.NumberTheory.Transcendence.Schanuel
