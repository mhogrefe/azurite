/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GridAction/Auxiliary.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.GridAction.Displacements
import Azurite.Theory.Schanuel.Schanuel.StateSpace.Reading

set_option linter.all false -- as in the upstream build

section

/-!
# Cost of changes in observables

Conditional entropies bound the distance between two flows from the same
point, yielding cost estimates for permutations of auxiliary coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open CAT Circuit Microstates StateSpace Filter
open scoped NNReal Topology

section
variable {X Y Z W : Type}

section ReadFlow

variable [Alphabet X]

private lemma compare [Reading] {A : StateSpace} (x : A X) (s : ℝ≥0)
    {f : X → Y} {g : X → Z} (h : Refines f g) :
    dist ((A.readRay f).flow s x) ((A.readRay g).flow s x) ≤
      s * √(shannon f - shannon g) := by
  let r := A.readRay f
  let t := A.readRay g
  have i := entropy_refines_lip h (t.flow s x) (r.flow s x)
  simp only [StateSpace.Proof.entropy_eq_bus] at i
  change r.bus _ - t.bus _ ≤ r.bus _ - t.bus _ + _ at i
  rw [Ray.bus_flow, Ray.bus_flow, dist_comm] at i
  have e := r.evi s x (t.flow s x)
  have d := t.evi s x (r.flow s x)
  rw [Ray.dist_flow] at e d
  rw [dist_comm] at d
  change dist (r.flow s x) (t.flow s x) ≤ _
  rcases (dist_nonneg (x := r.flow s x) (y := t.flow s x)).eq_or_lt with z|z
  · rw [← z]; positivity
  · apply le_of_mul_le_mul_left _ z
    linear_combination e/2 + d/2 + (s:ℝ)*i

variable (d : Microstates)

def spanTime : ℝ≥0 := ⟨d.hi - d.lo, sub_nonneg.mpr d.ok⟩

def readFlow (f : X → Y) (x : d.A X) : d.A X :=
  (d.A.readRay f).flow (spanTime d) x

lemma readFlow_bound [Reading] (f : X → Y) (g : X → Z) (x : d.A X) :
    dist (readFlow d f x) (readFlow d g x) ≤
      spanTime d * √(shannon (fun x => (f x, g x)) - shannon f) +
      spanTime d * √(shannon (fun x => (f x, g x)) - shannon g) := by
  refine (dist_triangle _ (readFlow d (fun x => (f x, g x)) x) _).trans
    (add_le_add ?_ (compare x _ Refines.snd))
  rw [dist_comm]
  exact compare x _ Refines.fst

lemma readFlow_map [Alphabet Y] (e : X ≃ Y) (f : Y → Z) (x : d.A X) :
    readFlow d f (run e x) = run e (readFlow d (fun x => f (e x)) x) := by
  unfold readFlow
  rw [StateSpace.Proof.ray_run d.A e f, Ray.flow_map]

lemma readFlow_right [Alphabet Y] (f : Y → Z) (x : d.A X) (y : d.A Y) :
    readFlow d (fun p => f p.2) (x ⊠ y) = x ⊠ readFlow d f y := by
  unfold readFlow
  rw [StateSpace.Proof.ray_right, Ray.flow_pack, StateSpace.Proof.flow_const]

lemma readFlow_disp [Reading] (p : Equiv.Perm X) (f : X → Y)
    {x : d.A X} (hx : run p x = x) :
    dist (run p (readFlow d f x)) (readFlow d f x) ≤
      2 * (spanTime d * √(shannon (fun x => (f x, f (p x))) - shannon f)) := by
  have e : readFlow d f x = run p (readFlow d (fun x => f (p x)) x) := by
    rw [← readFlow_map, hx]
  rw [dist_comm]
  nth_rw 1 [e]
  rw [dist_run, dist_comm]
  refine (readFlow_bound d _ _ _).trans ?_
  rw [shannon_equiv, two_mul]

/-- OrthonormalRows state with a hot statistic. -/
def fresh (f : X → Y) : d.A X := readFlow d f (d.cold _)

lemma fresh_id : fresh d (id : X → X) = d.hot X := by
  unfold fresh readFlow cold hot
  rw [StateSpace.Proof.flow_id, shift_anchor]
  exact congrArg _ (show d.lo + (d.hi - d.lo) = d.hi by ring)

lemma fresh_const (c : Y) : fresh d (fun _ : X => c) = d.cold X := by
  unfold fresh readFlow
  rw [StateSpace.Proof.flow_const]

lemma fresh_pack [Alphabet Y] (f : X → Z) (g : Y → W) :
    fresh d (Prod.map f g) = fresh d f ⊠ fresh d g := by
  unfold fresh readFlow cold
  rw [anchor_prod, StateSpace.Proof.ray_prod, Ray.flow_pack]

lemma fresh_map [Alphabet Y] (e : X ≃ Y) (f : Y → Z) :
    fresh d f = run e (fresh d (fun x => f (e x))) := by
  rw [fresh, fresh, ← readFlow_map, cold, cold, run_anchor]

lemma fresh_right [Alphabet Y] (f : Y → Z) :
    fresh d (fun p : X × Y => f p.2) = d.cold X ⊠ fresh d f := by
  rw [fresh, cold, anchor_prod, readFlow_right]
  rfl

lemma step_eq {ι : Type} [Finite ι] (n) :
    d.step ι n = fresh d (coarse n 0 ι) := by
  let e := ComplexDigits.chart n n rfl ι
  have h := fresh_map d e Prod.snd
  change fresh d (fun p => id p.2) = run e (fresh d (coarse n 0 ι)) at h
  rw [fresh_right, fresh_id] at h
  rw [step, splice, h]
  exact run_inv (X := d.A) e (fresh d _)

end ReadFlow

private lemma exists_key {p : Equiv.Perm (X × Y)} (hp : ∀ a, (p a).1 = a.1) :
    ∃ f, p = byKey f := by
  have hq (a) : (p.symm a).1 = a.1 := by rw [← hp, p.apply_symm_apply]
  let f (x : X) : Equiv.Perm Y := {
    toFun y := (p (x,y)).2
    invFun y := (p.symm (x,y)).2
    left_inv y := by
      dsimp only
      rw [show (x, (p (x,y)).2) = p (x,y) from Prod.ext (hp (x,y)).symm rfl, p.symm_apply_apply]
    right_inv y := by
      dsimp only
      rw [show (x, (p.symm (x,y)).2) = p.symm (x,y) from Prod.ext (hq (x,y)).symm rfl, p.apply_symm_apply]
  }
  exact ⟨f, Equiv.ext fun a => Prod.ext (hp a) rfl⟩

lemma aux_finite [Reading] (d : Microstates) [Alphabet X] [Alphabet Y]
    (p : Equiv.Perm (X × Y)) (hp : ∀ a, (p a).1 = a.1)
    (u : Y → Z) {x : d.A X} (hx : Lower d.lo x) :
    dist (run p (x ⊠ fresh d u)) (x ⊠ fresh d u) ≤
      2 * (spanTime d * √(
        shannon (fun a => (u a.2, u (p a).2)) - shannon (fun a : X × Y => u a.2))) := by
  rw [fresh, ← readFlow_right]
  refine readFlow_disp d _ _ ?_
  obtain ⟨f,rfl⟩ := exists_key hp
  exact hx f

private lemma sh_step {ι : Type} [Finite ι] (n) :
    shannon (coarse n 0 ι) = width (Deck ι n) / 2 := by
  rw [(fair_coarse (Nat.zero_le _)).shannon]
  unfold Deck Board
  rw [ComplexDigits.width_eq, ComplexDigits.width_eq, Nat.sub_zero, Nat.cast_add]
  ring

/-- A gate preserving "has delta" germwise acts with finite Step cost. -/
lemma step_near [Reading] (d : Microstates) {ι κ : Type} [Finite ι] [Finite κ]
    (p : ∀ n, Deck ι n ≃ Deck κ n)
    (h : ∀ᶠ x in germ (Deck ι), ∀ v, Delta x v →
      ∃ w, Delta (both (fun n => p n) x) w) :
    UL.Near Microstates.u (fun n => run (p n) (d.step ι n)) (d.step κ) := by
  let f n := coarse n 0 ι
  obtain ⟨C,hC⟩ := coarse_cost (fun n => p n) (fun _ => .equivalence _) f
    (h.mono fun _ h i => (delta_of_same 0 i).elim fun v => h v)
  use spanTime d * √C + spanTime d * √C
  filter_upwards [hC] with n hn
  let g := coarse n 0 κ
  rw [step_eq, step_eq, fresh_map d (p n) g, dist_run]
  have E : shannon (fun x => g (p n x)) = shannon (f n) := by
    rw [shannon_equiv, sh_step, sh_step]
    unfold width
    rw [Nat.card_congr (p n)]
  refine (readFlow_bound d (f n) _ _).trans ?_
  rw [E]
  have k := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (spanTime d).coe_nonneg
  exact add_le_add k k

end

/-! ## Cost API -/

variable {A : StateSpace} {X Y Z : ℕ → Type}

/-- Asymptotically free on these inputs. -/
def VanishingCost (x : ∀ n, A (X n)) (p : ∀ n, Equiv.Perm (X n)) : Prop :=
  Tendsto (fun n => dist (run (p n) (x n)) (x n)) gridFilter (𝓝 0)

namespace VanishingCost

variable {x : ∀ n, A (X n)} {p q : ∀ n, Equiv.Perm (X n)}

lemma of_fixed (h : ∀ᶠ n in gridFilter, run (p n) (x n) = x n) : VanishingCost x p :=
  (tendsto_const_nhds (x := (0:ℝ))).congr'
    (h.mono fun _ e => (dist_eq_zero.mpr e).symm)

lemma of_eq (h : VanishingCost x p) (e : ∀ n a, p n a = q n a) : VanishingCost x q :=
  (funext fun n => Equiv.ext (e n) : p = q) ▸ h

lemma trans (h : VanishingCost x p) (g : VanishingCost x q) : VanishingCost x (fun n => (p n).trans (q n)) := by
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using h.add g)
  intro n
  change dist (run ((show X n ⇝ X n from p n) ⨟ q n) (x n)) _ ≤ _
  rw [run_seq]
  exact (dist_triangle _ (run (q n) (x n)) _).trans_eq
    (congrArg (· + _) (dist_run _ _ _))

lemma symm (h : VanishingCost x p) : VanishingCost x (fun n => (p n).symm) := by
  refine h.congr (fun n => ?_)
  change _ = dist (run (invG (p n)) (x n)) (x n)
  rw [← dist_run (invG (show X n ⇝ X n from p n)) _ (x n), run_inv, dist_comm]

end VanishingCost

lemma vanishingCost_iff
    {x : ∀ n, A (X n)} {p : ∀ n, Equiv.Perm (X n)}
    {y : ∀ n, A (Y n)} {q : ∀ n, Equiv.Perm (Y n)}
    (e : ∀ n, X n ⇝ Y n) (he : ∀ n, run (e n) (x n) = y n)
    (hp : ∀ n a, e n (p n a) = q n (e n a)) :
    VanishingCost x p ↔ VanishingCost y q := by
  have h n : dist (run (p n) (x n)) (x n) = dist (run (q n) (y n)) (y n) := by
    have w : p n ⨟ e n = e n ⨟ q n := Equiv.ext (hp n)
    rw [← dist_run (e n), ← run_seq, w, run_seq, he]
  simp only [VanishingCost, h]

lemma vanishingCost_pack_iff (x : ∀ n, A (X n)) (y : ∀ n, A (Y n))
    (p : ∀ n, X n ⇝ X n) :
    VanishingCost (fun n => x n ⊠ y n) (fun n => p n ⨷ (idG : Y n ⇝ Y n)) ↔ VanishingCost x p := by
  have h n : dist (run (p n ⨷ idG) (x n ⊠ y n)) (x n ⊠ y n) =
      dist (run (p n) (x n)) (x n) := by
    rw [run_par, run_id, dist_pack_right]
  exact tendsto_congr h

lemma vanishingCost_extra_iff
    {x : ∀ n, A (X n)} {p : ∀ n, Equiv.Perm (X n)}
    {y : ∀ n, A (Y n)} {q : ∀ n, Equiv.Perm (Y n)}
    (z : ∀ n, A (Z n))
    (e : ∀ n, X n × Z n ⇝ Y n) (he : ∀ n, run (e n) (x n ⊠ z n) = y n)
    (hp : ∀ n a c, e n (p n a,c) = q n (e n (a,c))) :
    VanishingCost x p ↔ VanishingCost y q :=
  (vanishingCost_pack_iff x z p).symm.trans
    (vanishingCost_iff e he (fun n t => hp n t.1 t.2))

lemma vanishingCost_aux_base [Reading] {d : Microstates} [∀ n, Alphabet (X n)] [∀ n, Alphabet (Y n)]
    {x : ∀ n, d.A (X n)} (hx : ∀ᶠ n in gridFilter, Lower d.lo (x n))
    (u : ∀ n, Y n → Z n) (p : ∀ n, Equiv.Perm (X n × Y n)) (hp : ∀ n a, (p n a).1 = a.1)
    (safe : ∀ᶠ v in germ (fun n => X n × Y n),
      Same (both (fun n a => u n a.2) v) → Same (both (fun n a => u n (p n a).2) v)) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  have h := cost_of_germ (fun n (a : X n × Y n) => u n a.2) (fun n a => u n (p n a).2) safe
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hx.mono fun n => aux_finite d _ (hp n) _)
    (by simpa using (h.sqrt.const_mul (spanTime d : ℝ)).const_mul 2)

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
end

end

/-!
# Cost of auxiliary coordinates

A permutation fixing the grid coordinate has vanishing cost if the observed
outputs agree germwise whenever the observed inputs agree and the grid
positions differ by a bounded amount.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Circuit Microstates StateSpace Filter

section Triple

variable {X Y Z : Type}

def onXY (p : Equiv.Perm (X × Y)) : Equiv.Perm (X × Y × Z) :=
  (Equiv.prodAssoc ..).symm.trans
    ((p.prodCongr (.refl _)).trans (Equiv.prodAssoc ..))

lemma onXY_apply (p : Equiv.Perm (X × Y)) (a : X × Y × Z) :
    onXY p a = ((p (a.1,a.2.1)).1, (p (a.1,a.2.1)).2, a.2.2) := rfl

def onXZ (p : Equiv.Perm (X × Z)) : Equiv.Perm (X × Y × Z) :=
  let e := Equiv.prodCongr (.refl X) (Equiv.prodComm Y Z)
  e.trans ((onXY p).trans e.symm)

lemma onXZ_apply (p : Equiv.Perm (X × Z)) (a : X × Y × Z) :
    onXZ p a = ((p (a.1,a.2.2)).1, a.2.1, (p (a.1,a.2.2)).2) := rfl

end Triple

def subtract {X Y : Type} [AddGroup X] (g : Y → X) : Equiv.Perm (X × Y) :=
  (Equiv.prodComm ..).trans ((shear g).trans (Equiv.prodComm ..))

section Triple

variable {A : StateSpace} {X Y Z : ℕ → Type}
  (x : ∀ n, A (X n)) (y : ∀ n, A (Y n)) (z : ∀ n, A (Z n))

lemma vanishingCost_onXY (p : ∀ n, Equiv.Perm (X n × Y n)) :
    VanishingCost (fun n => x n ⊠ y n ⊠ z n) (fun n => onXY (p n)) ↔
      VanishingCost (fun n => x n ⊠ y n) p :=
  (vanishingCost_extra_iff z (fun _ => assocG) (fun _ => run_assoc ..) (fun _ _ _ => rfl)).symm

lemma vanishingCost_onXZ (p : ∀ n, Equiv.Perm (X n × Z n)) :
    VanishingCost (fun n => x n ⊠ y n ⊠ z n) (fun n => onXZ (p n)) ↔
      VanishingCost (fun n => x n ⊠ z n) p := by
  refine Iff.trans ?_ (vanishingCost_onXY x z y p)
  refine vanishingCost_iff (fun _ => idG ⨷ swapG) ?_ (fun _ _ => rfl)
  intro n
  rw [run_par, run_id, run_swap]

lemma vanishingCost_subtract [∀ n, AddGroup (X n)] (g : ∀ n, Y n → X n) :
    VanishingCost (fun n => x n ⊠ y n) (fun n => subtract (g n)) ↔
      VanishingCost (fun n => y n ⊠ x n) (fun n => shear (g n)) :=
  vanishingCost_iff (fun _ => swapG) (fun _ => run_swap ..) (fun _ _ => rfl)

end Triple

section Tow

/-- Conjugate the aux gate. -/
def hitch {X Y Z : Type} (p : Equiv.Perm (X × Y)) (tow : Equiv.Perm (X × Z)) :
    Equiv.Perm (X × Y × Z) :=
  (onXZ tow).trans ((onXY p).trans (onXZ tow).symm)

lemma hitch_apply {X Y Z : Type} (p : Equiv.Perm (X × Y)) (hp : ∀ a, (p a).1 = a.1)
    (tow : Equiv.Perm (X × Z)) (a) :
    hitch p tow a = (a.1, (p ((tow (a.1,a.2.2)).1,a.2.1)).2, a.2.2) := by
  apply (onXZ (Y := Y) tow).injective
  rw [hitch, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    onXY_apply, hp, onXZ_apply, onXZ_apply]

lemma vanishingCost_unhitch {A : StateSpace} {X Y Z : ℕ → Type}
    (x : ∀ n, A (X n)) (y : ∀ n, A (Y n)) (z : ∀ n, A (Z n))
    (p : ∀ n, Equiv.Perm (X n × Y n))
    (tow : ∀ n, Equiv.Perm (X n × Z n))
    (ht : VanishingCost (fun n => x n ⊠ z n) tow)
    (h : VanishingCost (fun n => x n ⊠ y n ⊠ z n) (fun n => hitch (p n) (tow n))) :
    VanishingCost (fun n => x n ⊠ y n) p := by
  apply (vanishingCost_onXY x y z p).mp
  have c := (vanishingCost_onXZ x y z tow).mpr ht
  refine (c.symm.trans (h.trans c)).of_eq ?_
  intro n a
  simp only [hitch, Equiv.trans_apply, Equiv.apply_symm_apply]

variable [Reading] {d : Microstates} {X Y Z U : ℕ → Type}
    [∀ n, Alphabet (X n)] [∀ n, Alphabet (Y n)] [∀ n, Alphabet (Z n)]

lemma vanishingCost_hitch
    {x : ∀ n, d.A (X n)} (hx : ∀ᶠ n in gridFilter, Lower d.lo (x n))
    (u : ∀ n, Y n → U n)
    (p : ∀ n, Equiv.Perm (X n × Y n)) (hp : ∀ n a, (p n a).1 = a.1)
    (m : ∀ n, X n → Z n)
    (safe : ∀ᶠ v in germ (fun n => X n × Y n),
      Same (both (fun n a => u n a.2) v) → Same (both (fun n a => m n a.1) v) →
      Same (both (fun n a => u n (p n a).2) v))
    (tow : ∀ n, Equiv.Perm (X n × Z n)) (hit : ∀ n a, m n (tow n a).1 = a.2)
    (ht : VanishingCost (fun n => x n ⊠ d.hot _) tow) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  refine vanishingCost_unhitch _ _ _ p tow ht ?_
  have eq n : fresh d (u n) ⊠ d.hot (Z n) = fresh d (Prod.map (u n) id) := by
    rw [fresh_pack, fresh_id]
  simp only [eq]
  refine vanishingCost_aux_base hx _ _ ?_ ?_
  · intro n a
    rw [hitch_apply _ (hp n)]
  let lift n (a : X n × Y n × Z n) := ((tow n (a.1,a.2.2)).1, a.2.1)
  have fair n : Fair (lift n) := by
    let e := (onXZ (Y := Y n) (tow n)).trans (Equiv.prodAssoc ..).symm
    change Fair (fun a => (e a).1)
    exact Fair.fst.comp (.equivalence e)
  filter_upwards [germ_pull lift fair safe] with v hv h
  specialize hv (h.both (fun _ => Prod.fst)) (h.mono fun n hn => by
    simp only [both, lift, hit]
    exact (congrArg Prod.snd hn :))
  unfold Same
  filter_upwards [h,hv] with n hn on
  simp only [both, hitch_apply _ (hp n)]
  exact Prod.ext on ((congrArg Prod.snd hn :))

end Tow

variable {d : Microstates} {ι : Type} [Finite ι] {x : d.Series ι}

lemma vanishingCost_hot (hx : d.Fine x) {Y : ℕ → Type} [∀ n, Alphabet (Y n)]
    (g : ∀ n, Y n → Deck ι n) :
    VanishingCost (fun n => x n ⊠ d.hot _) (fun n => subtract (g n)) :=
  (vanishingCost_subtract ..).mpr (.of_fixed (hx.caps.mono fun n c => c.upper (g n)))

lemma vanishingCost_tiny (hx : d.Fine x) {t} (ht : Probe t) :
    VanishingCost (fun n => x n ⊠ d.cold _) (fun n => subtract (tiny n (t n) ι)) :=
  (vanishingCost_subtract ..).mpr (hx.tight.low ht)

/-- Auxiliary cost lemma. -/
lemma vanishingCost_aux [Reading] (hx : d.Fine x)
    {Y U : ℕ → Type} [∀ n, Alphabet (Y n)]
    (u : ∀ n, Y n → U n)
    (p : ∀ n, Equiv.Perm (Deck ι n × Y n)) (hp : ∀ n a, (p n a).1 = a.1)
    (safe : ∀ᶠ v in germ (fun n => Deck ι n × Y n),
      Same (both (fun n a => u n a.2) v) →
      ∀ w, Delta (both (fun _ => Prod.fst) v) w →
      Same (both (fun n a => u n (p n a).2) v)) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  obtain ⟨t,ht,z⟩ := zoom_agree _ _ _ safe
  let m n := coarse n (t n) ι
  let lift n b := (view (ht.2 n) ι).symm (0,b)
  have add n a b : m n (a + lift n b) = m n a + b := by
    have g : GoodChart (view (ht.2 n) ι) := ComplexDigits.goodChart ..
    exact g.translate a b
  have ha : VanishingCost (fun n => x n ⊠ d.hot _) (fun n => shear (m n)) := hx.tight.high ht
  refine vanishingCost_hitch (hx.caps.mono fun _ c => c.lower) u p hp m z _ ?_
    (ha.trans (vanishingCost_hot hx lift).symm)
  intro n a
  change m n (a.1 + lift n (a.2 - m n a.1)) = a.2
  rw [add]
  abel

open scoped Topology

/-- A gate preserving "has delta" germwise preserves the high tail test
(from a fine input). -/
lemma high_run [Reading] {κ : Type} [Finite κ]
    (hx : d.Fine x)
    (p : ∀ n, Deck ι n ≃ Deck κ n)
    (h : ∀ᶠ v in germ (Deck ι), ∀ w, Delta v w →
      ∃ w', Delta (both (fun n => p n) v) w')
    {t} (ht : Probe t) :
    Tendsto (fun n => d.highTest (t n) (run (p n) (x n))) gridFilter (𝓝 0) := by
  let m n a := coarse n (t n) κ (p n a)
  have hm : ∀ᶠ v in germ (Deck ι), ∀ w, Delta v w → Same (both m v) := by
    filter_upwards [h, germ_pull (fun n => p n) (fun _ => .equivalence _)
      (same_coarse ht)] with v hv c w hw
    exact (hv w hw).elim c
  let Y n := ComplexDigits (n-t n) κ
  have c : VanishingCost (fun n => x n ⊠ d.hot (Y n)) (fun n => shear (m n)) := by
    simp only [← fresh_id]
    apply vanishingCost_aux hx _ _ (fun _ _ => rfl)
    filter_upwards [germ_pull (fun n (a : _ × Y n) => a.1) (fun _ => .fst) hm] with v hv i w hw
    exact (i.and (hv w hw)).mono fun _ e => congrArg₂ (· - ·) e.1 e.2
  change VanishingCost (fun n => run (p n) (x n) ⊠ d.hot (Y n))
    (fun n => shear (coarse n (t n) κ))
  refine (vanishingCost_iff (fun n => p n ⨷ idG) ?_ ?_).mp c
  · intro n
    rw [run_par, run_id]
  · exact fun _ _ => rfl

/-! ## Threads

Gates acting on pairs with equal hot and a delta. -/

abbrev AuxGrid (ι : Type) (Y : ℕ → Type) (n : ℕ) := Deck ι n × Y n

section Definition

variable {κ : Type} {Y U : ℕ → Type}

/-- A delta in presence of auxiliaries (hot must agree). -/
structure AuxDelta (u : ∀ n, Y n → U n)
    (v : Pairs (AuxGrid ι Y)) (w : ι → ℂ) : Prop where
  hot : Same (both (fun n a => u n a.2) v)
  deck : Delta (both (fun _ => Prod.fst) v) w

/-- Has differential `F` germwise, in presence of auxiliaries. -/
def HasAuxDifferential [∀ n, Alphabet (Y n)]
    (u : ∀ n, Y n → U n)
    (p : ∀ n, AuxGrid ι Y n ≃ AuxGrid κ Y n)
    (F : (ι → ℂ) → κ → ℂ) : Prop :=
  ∀ᶠ v in germ (AuxGrid ι Y), ∀ w, AuxDelta u v w →
    AuxDelta u (both (fun n => p n) v) (F w)

end Definition

namespace HasAuxDifferential

variable {κ μ : Type} {Y U : ℕ → Type} [∀ n, Alphabet (Y n)]
    {u : ∀ n, Y n → U n}

lemma trans [Finite κ] {p : ∀ n, AuxGrid ι Y n ≃ AuxGrid κ Y n}
    {q : ∀ n, AuxGrid κ Y n ≃ AuxGrid μ Y n} {F G}
    (h : HasAuxDifferential u p F) (g : HasAuxDifferential u q G) :
    HasAuxDifferential u (fun n => (p n).trans (q n)) (G ∘ F) := by
  unfold HasAuxDifferential
  filter_upwards [h, germ_pull (fun n => p n) (fun _ => .equivalence _) g] with v hv gv w d
  exact gv _ (hv w d)

lemma extra {Z W : ℕ → Type} [∀ n, Alphabet (Z n)]
    {p : ∀ n, Equiv.Perm (AuxGrid ι Y n)} {F}
    (h : HasAuxDifferential u p F) (z : ∀ n, Z n → W n) :
    HasAuxDifferential (fun n => Prod.map (u n) (z n)) (fun n => onXY (p n)) F := by
  let f n (a : AuxGrid ι (fun n => Y n × Z n) n) := (a.1,a.2.1)
  have fair n : Fair (f n) := by
    change Fair (fun a => ((Equiv.prodAssoc ..).symm a).1)
    exact Fair.fst.comp (.equivalence _)
  unfold HasAuxDifferential
  filter_upwards [germ_pull f fair h] with v hv w d
  specialize hv w ⟨d.hot.both (fun _ => Prod.fst), d.deck⟩
  refine ⟨(hv.hot.and d.hot).mono (fun n e => ?_), hv.deck⟩
  exact Prod.ext e.1 (congrArg Prod.snd e.2 :)

lemma drift_translate (g : ∀ n, Y n → Deck ι n)
    (h : ∀ v : Pairs Y, Same (both u v) → HasLift (both g v) 0) :
    HasAuxDifferential u (fun n => subtract (g n)) id ∧
      HasAuxDifferential u (fun n => (subtract (g n)).symm) id := by
  have straight (p : ∀ n, Equiv.Perm (AuxGrid ι Y n)) :=
    germ_pull (fun n a => (p n a).1) (fun _ => Fair.fst.comp (.equivalence _)) delta_lift
  constructor
  · unfold HasAuxDifferential
    filter_upwards [straight (fun n => subtract (g n))] with v s w d
    refine ⟨d.hot, s w ?_⟩
    have k := d.deck.drifts.sub (h (both (fun _ => Prod.snd) v) d.hot)
    rw [sub_zero] at k
    exact k
  · unfold HasAuxDifferential
    filter_upwards [straight (fun n => (subtract (g n)).symm)] with v s w d
    refine ⟨d.hot, s w ?_⟩
    have k := d.deck.drifts.add (h (both (fun _ => Prod.snd) v) d.hot)
    rw [add_zero] at k
    exact k

lemma cost_iff [Reading] (hx : d.Fine x)
    {p q : ∀ n, Equiv.Perm (AuxGrid ι Y n)}
    (hp : HasAuxDifferential u (fun n => (p n).symm) id) (hq : HasAuxDifferential u q id)
    (he : ∀ n a, (p n a).1 = (q n a).1) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p ↔
      VanishingCost (fun n => x n ⊠ fresh d (u n)) q := by
  let r n := (p n).symm.trans (q n)
  have c : VanishingCost (fun n => x n ⊠ fresh d (u n)) r := by
    refine vanishingCost_aux hx u r ?_ ?_
    · intro n a
      rw [show r n a = _ from (Equiv.trans_apply ..), ← he, Equiv.apply_symm_apply]
    · filter_upwards [hp.trans hq] with v k i w d
      exact (k w ⟨i,d⟩).hot
  constructor
  · intro h
    refine (h.trans c).of_eq ?_
    intro n a
    simp [r]
  · intro h
    refine (h.trans c.symm).of_eq ?_
    intro n a
    simp [r]

/-- Masking principle.

To show `p` is cheap, find a proxy `q` with the same deck output such
that its effect can be hidden by a cheap gate `s` — i.e., the deck
output of `s` is unchanged under `q`. We compare costs twice. -/
lemma mask [Reading] (hx : d.Fine x)
    {p q s : ∀ n, Equiv.Perm (AuxGrid ι Y n)}
    (hp : HasAuxDifferential u (fun n => (p n).symm) id) (hq : HasAuxDifferential u q id)
    (he : ∀ n a, (p n a).1 = (q n a).1)
    (hs : HasAuxDifferential u s id) (hi : HasAuxDifferential u (fun n => (s n).symm) id)
    (cs : VanishingCost (fun n => x n ⊠ fresh d (u n)) s)
    (hide : ∀ n a, (s n (q n a)).1 = (s n a).1) :
    VanishingCost (fun n => x n ⊠ fresh d (u n)) p := by
  have c := (cost_iff hx hi (hq.trans hs) (fun n a => (hide n a).symm)).mp cs
  refine (cost_iff hx hp hq he).mpr ((c.trans cs.symm).of_eq ?_)
  intro n a
  simp

end HasAuxDifferential

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
