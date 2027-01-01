/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Recenter/Construction.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import Azurite.Theory.Schanuel.Schanuel.Broadcast.Crossing
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Ultralimit
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Laws
public import Azurite.Theory.Schanuel.Schanuel.Recenter.Basic

set_option linter.all false -- as in the upstream build

section

/-!
# Flow and split for recentering

Products place the young coordinate before the old coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

open StateSpace Broadcast Circuit CAT Filter
open scoped NNReal Topology

section
variable {Z : Type*} [MetricSpace Z]

def idle (x : Z) : Ray Z where
  path _ := x
  speed := 0
  dist_eq _ _ := by simp

lemma idle_bus (x y : Z) : (idle x).bus y = 0 :=
  tendsto_nhds_unique ((idle x).tendsto_bus y) (by simp [idle])

lemma idle_flow [Space Z] [CompleteSpace Z] (x y : Z) (t : ℝ≥0) :
    (idle x).flow t y = y := by
  rw [eq_comm, ← dist_eq_zero, (idle x).dist_flow]
  simp [idle]

end

variable (B : Broadcast) (X : Type) [Alphabet X]

/-! ## Opposite rays -/

def heat : Ray (B X) where
  path t := B.ghz X 0 t
  speed := √(width X)
  dist_eq s t := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp
    rw [B.dist_ghz_sq X s.coe_nonneg t.coe_nonneg, mul_pow, Real.sq_sqrt (width_nonneg _)]
    simp [NNReal.dist_eq]

def gold : Ray (B.Late (B.young X)) := (heat B X).map B.isometry_still

def r : Ray (B.Late (B.young X ◇ B.old X)) :=
  (idle (gold B X 0)).pack (B.ancLine X).neg

lemma r_speed : (r B X).speed = √(width X) := by
  apply (sq_eq_sq₀ (r B X).speed_nonneg (Real.sqrt_nonneg _)).mp
  simp [r, idle]

lemma r_apply (s : ℝ≥0) :
    r B X s = gold B X 0 ⊠ B.anc X (-s : ℝ) := rfl

variable [AddCommGroup X]

/-- From X,P to Y,X coordinates: Y=X+P. -/
def g : B.old X ◇ B.young X ⇝ B.young X ◇ B.old X :=
  B.keyG Equiv.addLeft ⨟ swapG

def c : Ray (B.Late (B.young X ◇ B.old X)) :=
  ((idle (B.anc X 0)).pack (gold B X)).map (isometry_run (g B X))

lemma c_speed : (c B X).speed = √(width X) := by
  apply (sq_eq_sq₀ (c B X).speed_nonneg (Real.sqrt_nonneg _)).mp
  change ((idle _).pack (gold B X)).speed ^ 2 = _
  rw [Ray.pack_speed_sq]
  simp only [idle, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rfl

/-- The two rays are opposite. -/
lemma opposite (s : ℝ≥0) :
    dist (r B X s) (c B X s) = (s+s : ℝ) * √(width X) := by
  rw [r_apply]
  change dist (_ ⊠ _) (run (g B X) (_ ⊠ _)) = _
  rw [g, run_seq, ← run_swap _ (gold B X 0), dist_run]
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (width_nonneg X)]
  apply tendsto_nhds_unique
    ((((B.lim_anc X (-s : ℝ)).pack (B.lim_still (heat B X 0))).dist
      (((B.lim_anc X 0).pack (B.lim_still (heat B X s))).run _)).pow 2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_bottom (-s : ℝ), eventually_bottom 0] with n hs h
  simpa only [sub_neg_eq_add] using! (B.dist_cross_sq X Equiv.addLeft
    (fun p => (Equiv.addRight p).bijective)
    h le_rfl hs (neg_nonpos.mpr s.coe_nonneg) s.coe_nonneg).symm

lemma bus_sum (x : B.Late (B.young X ◇ B.old X)) :
    0 ≤ (r B X).bus x + (c B X).bus x := by
  refine ge_of_tendsto' (((r B X).tendsto_bus x).add ((c B X).tendsto_bus x)) fun s => ?_
  rw [r_speed, c_speed, ← mul_add]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have h := dist_triangle (r B X s) x (c B X s)
  rw [opposite, dist_comm _ x] at h
  linarith

/-! ## Shear algebra -/

-- On Y,X + fresh X': S adds X into X', U subtracts X' from X.
-- L adds X' into Y, j adds X into Y.
local notation "D" => B.young X ◇ B.old X
local notation "D+" => (D) ◇ B.old X

def pairG (p : Equiv.Perm (X × X)) : (D+) ⇝ (D+) :=
  let old := B.oldZip X X ⨟ B.oldPerm p ⨟ invG (B.oldZip X X)
  assocG ⨟ idG ⨷ old ⨟ invG assocG

def S : (D+) ⇝ (D+) := pairG B X (byKey Equiv.addLeft)

def U : (D+) ⇝ (D+) := pairG B X (swapG (A := X) (B := X) ⨟ shear (id : X → X) ⨟ swapG)

def L : (D+) ⇝ (D+) :=
  swapG ⨟ invG assocG ⨟ B.keyG Equiv.addLeft ⨷ idG ⨟ assocG ⨟ swapG

def j : (D) ⇝ (D) := swapG ⨟ g B X

def j₃ : (D+) ⇝ (D+) := j B X ⨷ idG

def changeG : (D+) ⇝ (D+) :=
  assocG ⨟ idG ⨷ swapG ⨟ invG assocG

lemma js : j₃ B X ⨟ S B X = S B X ⨟ j₃ B X := rfl

lemma ju : j₃ B X ⨟ U B X = U B X ⨟ L B X ⨟ j₃ B X := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change X at x y a
  change (x + y : X) = x - a + (a + y)
  abel

lemma sl : S B X ⨟ L B X = L B X ⨟ S B X ⨟ j₃ B X := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change X at x y a
  exact add_assoc x a y

lemma usu : U B X ⨟ S B X ⨟ U B X =
    idG ⨷ (B.oldPerm (Equiv.neg X)) ⨟ changeG B X := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  change X at x y a
  change ((y, x-a-(x-a+a)), x-a+a) = ((y, -a), x)
  rw [sub_add_cancel, sub_right_comm, sub_self, zero_sub]

lemma L_fix (t : ℝ≥0) (x : B.Late (B.old X)) :
    run (L B X) ((gold B X t ⊠ x) ⊠ B.anc X t) =
      (gold B X t ⊠ x) ⊠ B.anc X t := by
  have h : run (B.keyG Equiv.addLeft) (B.anc X t ⊠ gold B X t) = _ :=
    B.run_keyG _ t.coe_nonneg le_rfl
  rw [L, run_seq, run_swap, run_seq, run_inv_assoc, run_seq, run_par, run_id, h, run_seq,
    run_assoc, run_swap]
  rfl

variable {B X} {A : StateSpace} (m : B.LimitEmbedding A)

omit [AddCommGroup X] in
lemma pairG_fix {p : Equiv.Perm (X × X)} {x y : A X}
    (h : run p (x ⊠ y) = x ⊠ y) (w : B.Late (B.young X)) :
    run (pairG B X p) ((w ⊠ m.put x) ⊠ m.put y) =
      (w ⊠ m.put x) ⊠ m.put y := by
  unfold pairG
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_seq, ← m.put_pack,
    run_seq, ← m.put_run, h, m.put_pack, run_inv, run_inv_assoc]

lemma S_fix {x : A X} (hx : Lower 0 x) (w : B.Late (B.young X)) :
    run (S B X) ((w ⊠ m.put x) ⊠ B.anc X 0) = (w ⊠ m.put x) ⊠ B.anc X 0 := by
  rw [← m.put_anchor]
  exact pairG_fix m (hx _) w

lemma U_fix {x : A X} {v : ℝ} (hx : Upper v x) (w : B.Late (B.young X)) :
    run (U B X) ((w ⊠ m.put x) ⊠ B.anc X v) = (w ⊠ m.put x) ⊠ B.anc X v := by
  rw [← m.put_anchor]
  apply pairG_fix
  rw [run_seq, run_swap, run_seq, hx, run_swap]

def z (t : ℝ≥0) (x : A X) : B.Late (D) :=
  run (g B X) (m.put x ⊠ gold B X t)

def y (t : ℝ≥0) (x : A X) : B.Late (D) := (r B X).flow t (z m t x)

lemma z_extra (t : ℝ≥0) (x : A X) (v : ℝ) :
    z m t x ⊠ B.anc X v =
      run (j₃ B X) ((gold B X t ⊠ m.put x) ⊠ B.anc X v) := by
  rw [j₃, run_par, run_id, j, run_seq, run_swap]
  rfl

variable {x : A X} {t : ℝ≥0}

lemma S_z (hx : Lower 0 x) (t : ℝ≥0) :
    run (S B X) (z m t x ⊠ B.anc X 0) = z m t x ⊠ B.anc X 0 := by
  rw [z_extra, ← run_seq, js, run_seq, S_fix m hx]

lemma U_z (hx : Upper t x) :
    run (U B X) (z m t x ⊠ B.anc X t) = z m t x ⊠ B.anc X t := by
  rw [z_extra, ← run_seq, ju, run_seq, U_fix m hx, run_seq, L_fix]

/-- At initial temperature the label change is free (for change-of-law estimate). -/
lemma z_initial (hx : Lower 0 x) :
    z m 0 x = gold B X 0 ⊠ m.put x := by
  have h := congrArg (fun p => run p ((gold B X 0 ⊠ m.put x) ⊠ B.anc X 0)) (sl B X)
  have hl := L_fix B X 0 (m.put x)
  rw [NNReal.coe_zero] at hl
  rw [run_seq, S_fix m hx, hl, run_seq, hl, run_seq, S_fix m hx, ← z_extra] at h
  exact (isometry_pack_right _).injective h.symm

/-! ## Computation after flowing -/

lemma fresh_flow (B : Broadcast) (X : Type) [Alphabet X] (t : ℝ≥0) :
    (B.ancLine X).neg.flow t (B.anc X t) = B.anc X 0 := by
  rw [← (B.ancLine X).shift_neg, ← ancLine_apply, Line.shift_line]
  simp

section
variable [StateSpace.Facts]

include m in
lemma U_r (s : ℝ≥0) (v : ℝ) (hv : -↑s ≤ v) :
    run (U B X) (r B X s ⊠ B.anc X v) = r B X s ⊠ B.anc X v := by
  rw [r_apply, ← m.put_anchor _ (-↑s)]
  exact U_fix m (A.caps_anchor le_rfl hv).upper _

lemma U_y (hx : Upper t x) :
    run (U B X) (y m t x ⊠ B.anc X 0) = y m t x ⊠ B.anc X 0 := by
  let r' := (r B X).pack (B.ancLine X).neg
  have he : r'.map (isometry_run (U B X)) = r' := Ray.ext fun s => U_r m s _ le_rfl
  have hf := r'.flow_map (isometry_run (U B X)) t (z m t x ⊠ B.anc X t)
  rw [he, U_z m hx, Ray.flow_pack, fresh_flow] at hf
  exact hf.symm

lemma US_y (hx : Upper t x) :
    run (U B X) (run (S B X) (y m t x ⊠ B.anc X 0)) =
      run (changeG B X) (y m t x ⊠ B.anc X 0) := by
  have h := congrArg (fun p => run p (y m t x ⊠ B.anc X 0)) (usu B X)
  rw [run_seq, U_y m hx, run_seq, run_seq, run_par, run_id, run_anc] at h
  exact h

lemma bus_S_y (hx : Upper t x) :
    ((r B X).pack (idle (B.anc X 0))).bus
      (run (S B X) (y m t x ⊠ B.anc X 0)) = 0 := by
  let r' := (r B X).pack (idle (B.anc X 0))
  have he : r'.map (isometry_run (U B X)) = r' :=
    Ray.ext fun s => U_r m s _ (neg_nonpos.mpr s.coe_nonneg)
  let fresh := (idle (gold B X 0 ⊠ B.anc X 0)).pack (B.ancLine X).neg
  have hr : fresh.map (isometry_run (changeG B X)) = r' := by
    refine Ray.ext fun s => ?_
    change run (changeG B X) ((_ ⊠ _) ⊠ _) = _
    rw [changeG, run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_inv_assoc]
    rfl
  change r'.bus _ = 0
  rw [← r'.bus_map (isometry_run (U B X)), he, US_y m hx, ← hr, fresh.bus_map,
    Ray.bus_pack, idle_bus, ← ancLine_apply, Line.neg_bus, zero_mul, zero_add]

end

lemma c_z (t : ℝ≥0) (x : A X) : (c B X).bus (z m t x) = -t * (r B X).speed ^ 2 := by
  rw [c, z, Ray.bus_map, Ray.bus_pack, idle_bus, zero_add, Ray.bus_ray, r_speed]
  rfl

variable [StateSpace.Facts]

/-- Shearing the would-be result preserves the distance allowance and has
Busemann value zero via swap, so is itself the precise flow. -/
lemma S_y (hx : Caps 0 t x) :
    run (S B X) (y m t x ⊠ B.anc X 0) = y m t x ⊠ B.anc X 0 := by
  let r' := (r B X).pack (idle (B.anc X 0))
  have hs : r'.speed = (r B X).speed := by
    apply (sq_eq_sq₀ r'.speed_nonneg (r B X).speed_nonneg).mp
    simp [r', idle]
  have hf : r'.flow t (z m t x ⊠ B.anc X 0) = y m t x ⊠ B.anc X 0 := by
    rw [Ray.flow_pack, idle_flow]
    rfl
  refine Eq.trans (r'.eq_flow ?_ ?_) hf
  · rw [hs, ← S_z m hx.lower t, dist_run, dist_pack_right, y, Ray.dist_flow]
  · rw [hs]
    unfold r'
    rw [bus_S_y m hx.upper, Ray.bus_pack, idle_bus, add_zero, sub_eq_add_neg,
      ← neg_mul, ← c_z m t x]
    exact bus_sum ..

/-- The exact spectator split. -/
lemma splits (hx : Caps 0 t x) :
    ∃ a, y m t x = a ⊠ B.anc X 0 := by
  have h := US_y m hx.upper
  rw [S_y m hx, U_y m hx.upper, changeG] at h
  obtain ⟨a, h'⟩ := Saturated.split (y m t x) (B.anc X 0)
  rw [← h, dist_self, dist_le_zero] at h'
  exact ⟨a, h'⟩

lemma r_y (hx : Caps 0 t x) : (r B X).bus (y m t x) = 0 := by
  obtain ⟨a, h⟩ := splits m hx
  rw [h, r, Ray.bus_pack, idle_bus, ← ancLine_apply, Line.neg_bus, zero_mul, zero_add]

lemma recover (hx : Caps 0 t x) :
    z m t x = (c B X).flow t (y m t x) := by
  apply Ray.eq_flow
  · rw [dist_comm, y, Ray.dist_flow, r_speed, c_speed]
  · have h := bus_sum B X (y m t x)
    rw [r_y m hx, zero_add] at h
    rw [c_z, r_speed, c_speed]
    linarith

lemma r_z (hx : Caps 0 t x) : (r B X).bus (z m t x) = t * (r B X).speed ^ 2 :=
  sub_eq_zero.mp (by rw [← Ray.bus_flow]; exact r_y m hx)

lemma persists (hx : Caps 0 t x) (s : ℝ≥0) :
    y m (t+s) x = y m t x := by
  have hx' : Caps 0 ↑(t+s) x := hx.mono le_rfl (by simp)
  have h : z m t x = (r B X).flow s (z m (t+s) x) := by
    apply Ray.eq_flow
    · rw [z, z, dist_run, dist_pack_left, (gold B X).dist_eq, r_speed]
      rw [show dist (t+s) t = s by simp [NNReal.dist_eq]]
      exact le_rfl
    · rw [r_z m hx, r_z m hx', NNReal.coe_add, add_mul, add_sub_cancel_right]
  rw [y, y, h, ← Ray.flow_add, add_comm s]

/-! ## Map -/

lemma exists_out (x : A X) :
    ∃ a, ∀ t : ℝ≥0, Caps 0 t x → y m t x = a ⊠ B.anc X 0 := by
  by_cases h : ∃ t : ℝ≥0, Caps 0 t x
  · obtain ⟨t, ht⟩ := h
    obtain ⟨a, e⟩ := splits m ht
    exact ⟨a, fun u hu => by rw [← persists m hu t, add_comm, persists m ht, e]⟩
  · exact ⟨gold B X 0, fun u hu => (h ⟨u, hu⟩).elim⟩

def post (x : A X) : B.Late (B.young X) := (exists_out m x).choose

lemma split (hx : Caps 0 t x) : y m t x = post m x ⊠ B.anc X 0 :=
  (exists_out m x).choose_spec t hx

lemma iso {x' : A X} (hx : Caps 0 t x) (hx' : Caps 0 t x') :
    dist (post m x) (post m x') = dist x x' := by
  rw [← dist_pack_right _ _ (B.anc X 0), ← split m hx, ← split m hx',
    show dist x x' = dist (z m t x) (z m t x') by simp [z]]
  apply le_antisymm
  · exact (r B X).dist_flow_le ..
  · rw [recover m hx, recover m hx']
    exact (c B X).dist_flow_le ..

end OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof
end
end

end

/-!
# Properties of the recentering
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

open StateSpace Broadcast Circuit CAT Filter
open scoped NNReal Topology

/-! ## Change of law estimate -/

lemma slope {Z : Type*} [MetricSpace Z] [Space Z] (p q : Ray Z)
    (C d : ℝ) (h : ∀ t : ℝ≥0, dist (p t) (q t) ≤ C + 2*t*d)
    (t : ℝ≥0) : dist (p t) (q t) ≤ dist (p 0) (q 0) + 2*t*d := by
  let f (s : ℝ≥0) := dist (p s) (q s) - 2*s*d
  have H (s) : f s ≤ ⨆ s, f s :=
    le_ciSup (f := f) ⟨C, by rintro _ ⟨s, rfl⟩; exact sub_le_iff_le_add.mpr (h s)⟩ s
  have M (r : Ray Z) (s : ℝ≥0) : r s = chord (r 0) (r (s+s)) halfTime := by
    apply eq_chord <;>
      rw [Ray.dist_eq, Ray.dist_zero] <;>
      simp [NNReal.dist_eq] <;> linarith
  have step : (⨆ s, f s) ≤ dist (p 0) (q 0) / 2 + (⨆ s, f s) / 2 := by
    apply ciSup_le
    intro s
    have h₁ := dist_chord_le (p 0) (p (s+s)) (q 0) (q (s+s)) halfTime
    rw [← M, ← M, coe_halfTime] at h₁
    have h₂ := H (s+s)
    dsimp [f] at h₂ ⊢
    linarith
  exact sub_le_iff_le_add.mp ((H t).trans (by linarith))

variable (B : Broadcast) {X Y : Type}
  [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]

def delta (e : Equiv.Perm (X × X)) : ℝ :=
  √(width ↥(Set.range fun p => (e p).2 - p.2))

lemma early_bound (e : Equiv.Perm (X × X)) (a b : B X) (t : ℝ≥0) :
    dist (run e (a ⊠ heat B X t)) (b ⊠ heat B X t) ≤
      dist (run e (a ⊠ heat B X 0)) (b ⊠ heat B X 0) + 2*t*delta e := by
  let o := B.ghz X 0 0
  refine slope (((idle a).pack (heat B X)).map (isometry_run e)) ((idle b).pack (heat B X))
    (dist a o + dist o b) (delta e) ?_ t
  intro s
  let w := heat B X s
  have h : dist (run e (o ⊠ w)) (o ⊠ w) ≤ 2*s*delta e := by
    rw [dist_comm, delta]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (width_nonneg _)]
    exact (B.dist_run_split_sq_le e le_rfl s.coe_nonneg).trans_eq (by ring)
  change dist (run e (a ⊠ w)) (b ⊠ w) ≤ _
  refine (dist_triangle4 _ (run e (o ⊠ w)) (o ⊠ w) _).trans ?_
  rw [dist_run, dist_pack_right, dist_pack_right]
  linarith

lemma late_bound (p : B.old X ◇ B.young X ⇝ B.old X ◇ B.young X)
    (a b : B.Late (B.old X)) (t : ℝ≥0) :
    dist (run p (a ⊠ gold B X t)) (b ⊠ gold B X t) ≤
      dist (run p (a ⊠ gold B X 0)) (b ⊠ gold B X 0) + 2*t*delta p.e := by
  have l (s) := ((a.lim_rep.pack (B.lim_still (heat B X s))).run p).dist
    (b.lim_rep.pack (B.lim_still (heat B X s)))
  exact le_of_tendsto_of_tendsto' (l t) ((l 0).add_const _) fun _ =>
    early_bound B p.e _ _ t

omit [AddCommGroup X] [AddCommGroup Y] in
lemma run_gold (f : X ≃ Y) (t : ℝ≥0) :
    run (B.youngPerm f) (gold B X t) = gold B Y t := by
  change run _ (B.still (B.ghz X 0 t)) = B.still (B.ghz Y 0 t)
  rw [← B.still_run, B.run_ghz f t.coe_nonneg]

def gg (f : X ≃ Y) := B.youngPerm f ⨷ B.oldPerm f

/-- Correction for the additive defect of the coordinate change. -/
def corrG (f : X ≃ Y) :=
  invG (B.oldPerm f ⨷ B.youngPerm f) ⨟ g B X ⨟ gg B f ⨟ invG (g B Y)

lemma delta_corr (f : X ≃ Y) :
    delta (corrG B f).e =
      √(width ↥(Set.range fun p : X × X => f (p.1+p.2) - f p.1 - f p.2)) := by
  have h (a b : X) :
      ((corrG B f).e (f a, f b)).2 = f (a+b) - f a := by
    change -(f (f.symm (f a))) + f (f.symm (f a) + f.symm (f b)) = _
    rw [f.symm_apply_apply, f.symm_apply_apply]
    abel
  unfold delta
  congr 3
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    exact ⟨(a, b), congrArg (· - f b) (h a b).symm⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨(f a, f b), congrArg (· - f b) (h a b)⟩

variable {B} {A : StateSpace} (m : B.LimitEmbedding A) [StateSpace.Facts]
  {x : A X} {v : A Y} {t : ℝ≥0}

lemma estimate (f : X ≃ Y) (hx : Caps 0 t x) (hv : Caps 0 t v) :
    dist (run (B.youngPerm f) (post m x)) (post m v) ≤ dist (run f x) v +
      2*t*√(width ↥(Set.range fun p : X × X => f (p.1+p.2) - f p.1 - f p.2)) := by
  have e (s) : dist (run (corrG B f)
      (run (B.oldPerm f) (m.put x) ⊠ gold B Y s)) (m.put v ⊠ gold B Y s) =
      dist (run (gg B f) (z m s x)) (z m s v) := by
    rw [corrG, run_seq, run_inv_par, run_inv]
    have e : run (invG (B.youngPerm f)) (gold B Y s) = gold B X s := by
      rw [← run_gold B f, run_inv]
    rw [e, run_seq, run_seq, ← dist_run (g B Y), run_inv']
    rfl
  have h := late_bound B (corrG B f) (run (B.oldPerm f) (m.put x)) (m.put v) t
  rw [delta_corr, e, e, z_initial m hx.lower, z_initial m hv.lower, gg, run_par,
    run_gold, dist_pack_left, ← m.put_run, m.dist_put] at h
  have hr : (r B X).map (isometry_run (gg B f)) = r B Y := by
    refine Ray.ext fun s => ?_
    change run _ (r B X s) = _
    rw [r_apply, gg, run_par, run_gold, run_anc]
    rfl
  have hf : dist (run (gg B f) (y m t x)) (y m t v) ≤
      dist (run (gg B f) (z m t x)) (z m t v) := by
    rw [y, y, ← Ray.flow_map (r B X) (isometry_run (gg B f)), hr]
    exact Ray.dist_flow_le ..
  rw [split m hx, split m hv, gg, run_par, run_anc, dist_pack_right] at hf
  exact hf.trans h

lemma warms (X : Type) [Alphabet X] [AddCommGroup X] (t : ℝ≥0) :
    post m (A.anchor X t) = B.still (B.ghz X 0 t) := by
  have h := split m (t := t) (x := A.anchor X t) (A.caps_anchor t.coe_nonneg le_rfl)
  have hg : run (B.keyG Equiv.addLeft) (B.anc X t ⊠ gold B X t) =
      B.anc X t ⊠ gold B X t :=
    B.run_keyG _ t.coe_nonneg le_rfl
  rw [y, z, m.put_anchor, g, run_seq, hg, run_swap, r, Ray.flow_pack, idle_flow, fresh_flow] at h
  exact (isometry_pack_right _).injective h.symm

/-! ## Products -/

section
variable {R S T V E F : B.Reg}

def zip (p : R ◇ T ⇝ E) (q : S ◇ V ⇝ F) :
    (R ◇ S) ◇ T ◇ V ⇝ E ◇ F :=
  assocG ⨟ idG ⨷ (invG assocG ⨟ swapG ⨷ idG ⨟ assocG) ⨟ invG assocG ⨟ p ⨷ q

omit [StateSpace.Facts] in
lemma zip_run (p : R ◇ T ⇝ E) (q : S ◇ V ⇝ F)
    (a : B.Late R) (b : B.Late S) (c : B.Late T) (d : B.Late V) :
    run (zip p q) ((a ⊠ b) ⊠ c ⊠ d) = run p (a ⊠ c) ⊠ run q (b ⊠ d) := by
  rw [zip, run_seq, run_assoc, run_seq, run_par, run_id, run_seq, run_seq, run_inv_assoc,
    run_seq, run_par, run_swap, run_id, run_assoc, run_inv_assoc, run_par]

end

lemma tensors (hx : Caps 0 t x) (hv : Caps 0 t v) :
    post m (x ⊠ v) = run (B.youngZip X Y) (post m x ⊠ post m v) := by
  let zo := B.oldZip X Y
  let zy := B.youngZip X Y
  have e : zip zo zy ⨟ g B (X × Y) = g B X ⨷ g B Y ⨟ zip zy zo := rfl
  have goldzip (s : ℝ≥0) :
      gold B (X × Y) s = run zy (gold B X s ⊠ gold B Y s) := by
    change B.still (B.ghz _ 0 s) = _
    rw [B.ghz_prod X Y s.coe_nonneg, B.still_pack]
    rfl
  have rz : ((r B X).pack (r B Y)).map (isometry_run (zip zy zo)) = r B (X × Y) := by
    refine Ray.ext fun s => ?_
    change run _ (r B X s ⊠ r B Y s) = _
    rw [r_apply, r_apply, r_apply, zip_run, goldzip, anc_prod]
  have hz : z m t (x ⊠ v) = run (zip zy zo) (z m t x ⊠ z m t v) := by
    rw [z, m.put_pack, goldzip, ← zip_run zo zy, ← run_seq, e, run_seq, run_par]
    rfl
  have hy : y m t (x ⊠ v) = run (zip zy zo) (y m t x ⊠ y m t v) := by
    rw [y, hz, ← rz, Ray.flow_map, Ray.flow_pack]
    rfl
  rw [split m (hx.pack hv), split m hx, split m hv, zip_run, anc_prod] at hy
  exact (isometry_pack_right _).injective hy

/-! ## W centers -/

omit [StateSpace.Facts] in
lemma pack_fixed {R S : B.Reg} (b : B.Late S) : WMap (fun a : B.Late R => a ⊠ b) where
  continuous := (isometry_pack_right b).continuous
  map f h e := by
    have m := PreservesInterpolation.wMap_pack.map f (ContinuousMap.const _ b) h e
    rw [wCenter_const] at m
    exact m

lemma centers (f : C(Circle, A X)) (hf : ∀ s, Caps 0 t (f s))
    (h : C(Circle, B.Late (B.young X))) (hh : ∀ s, post m (f s) = h s) :
    post m (wCenter f) = wCenter h := by
  have hz : WMap (z m t (X := X)) :=
    (PreservesInterpolation.wMap_run (g B X)).comp ((pack_fixed (gold B X t)).comp m.wMap_put)
  let zz : C(Circle, _) := ⟨_, hz.continuous.comp f.continuous⟩
  let yy : C(Circle, _) := ⟨_, (pack_fixed (B.anc X 0)).continuous.comp h.continuous⟩
  have e (s : Circle) : dist (zz s) (yy s) = t*(r B X).speed := by
    change dist (z m t (f s)) (h s ⊠ B.anc X 0) = _
    rw [← hh, ← split m (hf s), y, Ray.dist_flow]
  apply (isometry_pack_right (B.anc X 0)).injective
  dsimp only
  rw [← split m (caps_wCenter f hf)]
  refine ((r B X).eq_flow ?_ ?_).symm
  · rw [hz.map f zz (fun _ => rfl), (pack_fixed _).map h yy (fun _ => rfl)]
    simpa [e] using dist_wCenter_le zz yy
  · rw [r_z m (caps_wCenter f hf), sub_self, r, Ray.bus_pack, idle_bus,
      ← ancLine_apply, Line.neg_bus]
    simp

def build : Recenter B A where
  send := post m
  dist_send hx hv := iso m (t := ⟨_, hx.ordered⟩) hx hv
  send_pack hx hv := tensors m (t := ⟨_, hx.ordered⟩) hx hv
  send_anchor X _ _ _ ht := warms m X ⟨_, ht⟩
  send_wCenter f hf := centers m (t := ⟨_, (hf 1).ordered⟩) f hf
  run_estimate hx hv f := estimate m (t := ⟨_, hx.ordered⟩) f hx hv

end OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

namespace OAI.NumberTheory.Transcendence.Schanuel

public theorem Recenter.Laws.of_estimates [StateSpace.Facts] : Recenter.Laws where
  supplies m := ⟨Recenter.Proof.build m⟩

end OAI.NumberTheory.Transcendence.Schanuel
