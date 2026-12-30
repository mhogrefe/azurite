/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Meromorphic/Approximation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Meromorphic.Averages
import Azurite.Theory.Schanuel.Schanuel.Leakage.Jets
public import Azurite.Theory.Schanuel.Curves.Continuation.Accuracy
public import Azurite.Theory.Schanuel.Schanuel.Meromorphic.MatrixBounds
public import Azurite.Theory.Schanuel.OAI.Analysis.RealBounds

set_option linter.all false -- as in the upstream build

section

/-! # Analytic laws of sheetTransport, and analytic variation of exactTransport -/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
variable [Fintype Z] [DecidableEq Z]

lemma analytic_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    {z : ℂ} (hz : segment ℝ w.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => sheetTransport p q D (w.move t)) z :=
  Leakage.analyticAt_l2.mpr (analytic_air_entry p q D w hz)

lemma analytic_arc (P Q : Vertex A Z) (D : ℕ) {s : ℂ}
    (hP : segment ℝ P.z (P.path s) ⊆ Base L)
    (hQ : segment ℝ Q.z (Q.path s) ⊆ Base L) :
    AnalyticAt ℂ (fun t => exactTransport (P.atZ t) (Q.atZ t) D) s :=
  Leakage.analyticAt_l2.mpr fun a b =>
    (jet_exactTransport _ _ D a b (P.path_analytic s) (Q.path_analytic s) hP hQ).1

lemma laws (hA : 0 < A.deg) : TransportLaws A Z where
  sheetTransport_shift := sheetTransport_shift
  sheetTransport_band p q D w j := wave_band p w q D j 0
  analytic_sheetTransport := analytic_sheetTransport
  principal p q D a b n hn := by
    let f := fun t => sheetTransport p q D (p.move t) a b -
      if a = b.2 then (t-q)^b.1.val else 0
    rw [taylorSeries_comp_const_add 0 p.z f, add_zero]
    exact principal hA p q D a b n hn
  jet p q D a b := by
    rw [taylorSeries_comp_const_add 0 q.z (fun t => sheetTransport p q.z D (q.move t) a.2 b), add_zero]
    exact coeff_exactTransport p q D a b
  exactTransport_band p q D i j := wave_band p q q.z D j i

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
end

end

section

/-! # Exponential Cauchy estimates, also for matrices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Real Metric Topology Filter PowerSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {c : ℂ} {r b : ℝ} {f : ℂ → E}

def Disk (c : ℂ) (r b : ℝ) (f : ℂ → E) : Prop :=
  ∀ z, dist z c ≤ exp (-r) → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ exp b

lemma Disk.onDisk (h : Disk c r b f) : Curves.Continuation.OnDisk r b c f where
  diff := (show AnalyticOnNhd ℂ f (closedBall c (exp (-r))) from fun z hz => (h z hz).1)
    |>.differentiableOn |>.diffContOnCl_ball Set.Subset.rfl
  bound z hz := (h z hz.le).2

lemma Disk.analytic (h : Disk c r b f) : AnalyticAt ℂ f c :=
  (h c (by simpa using exp_nonneg _)).1

variable [CompleteSpace E]

lemma Disk.cauchy (h : Disk c r b f) (n : ℕ) :
    ‖tcoeff f c n‖ ≤ exp (b + n*r) :=
  h.onDisk.tcoeff n

lemma sum_tcoeff {s : ℝ} (hf : DifferentiableOn ℂ f (ball c s))
    {z} (hz : z ∈ ball c s) :
    HasSum (fun n => (z-c)^n • tcoeff f c n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n => by
    rw [tcoeff, smul_comm]

lemma Disk.tail (h : Disk c r b f) {s : ℝ} (hs : r+1 ≤ s)
    {z} (hz : dist z c ≤ exp (-s)) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, (z-c)^k • tcoeff f c k - f z‖ ≤
      exp (b + 1 + (r-s)*n) := by
  have inb : z ∈ ball c (exp (-r)) := hz.trans_lt (exp_lt_exp.mpr (by linarith))
  have small : exp (r-s) < 1 := exp_lt_one_iff.mpr (by linarith)
  have est k : ‖(z-c)^k • tcoeff f c k‖ ≤ exp b * exp (r-s) ^ k := by
    rw [norm_smul, norm_pow, ← dist_eq_norm]
    calc
      _ ≤ exp (-s)^k * exp (b + k*r) := by gcongr; exact h.cauchy k
      _ = _ := by rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add]; ring_nf
  refine (norm_sub_le_of_geometric_bound_of_hasSum small est
    (sum_tcoeff h.onDisk.diff.differentiableOn inb) n).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - exp (r-s)), ← exp_natCast_mul, ← exp_add]
  have e : exp 1 * exp (r-s) ≤ 1 := by rw [← exp_add]; exact exp_le_one_iff.mpr (by linarith)
  rw [show b+1+(r-s)*n = b+n*(r-s)+1 by ring, exp_add _ 1, mul_assoc]
  exact le_mul_of_one_le_right (exp_nonneg _) (by linarith [add_one_le_exp 1])

lemma Disk.high (h : Disk c r b f) {s : ℝ} (hs : r+1 ≤ s)
    {z} (hz : dist z c ≤ exp (-s)) (n : ℕ) (hv : ∀ k < n, tcoeff f c k = 0) :
    ‖f z‖ ≤ exp (b + 1 + (r-s)*n) := by
  have t := h.tail hs hz n
  rw [Finset.sum_eq_zero (fun k hk => by rw [hv k (Finset.mem_range.mp hk), smul_zero]),
    zero_sub, norm_neg] at t
  exact t

lemma map_tcoeff (hf : AnalyticAt ℂ f c) (g : E →L[ℂ] ℂ) (n : ℕ) :
    g (tcoeff f c n) = coeff n (taylorSeries c (fun z => g (f z))) := by
  symm
  refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => g (tcoeff f c n)) ?_ n
  obtain ⟨s,hs,h⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [ball_mem_nhds c hs] with z hz
  refine (g.hasSum (sum_tcoeff h.differentiableOn hz)).congr_fun fun k => ?_
  simp [mul_comm]

lemma tcoeff_scalar (g : ℂ → ℂ) (n : ℕ) :
    tcoeff g c n = coeff n (taylorSeries c g) := by
  simp [tcoeff, coeff_taylorSeries, div_eq_inv_mul]

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

lemma tcoeff_apply {f : ℂ → Matrix m n ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ) (a b) :
    tcoeff f c k a b = coeff k (taylorSeries c (fun z => f z a b)) :=
  map_tcoeff hf ((Matrix.entryLinearMap ℂ ℂ a b).mkContinuous 1
    (fun x => by rw [one_mul]; exact Matrix.norm_entry_le_l2_opNorm x a b)) k

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
end

end

section

/-! # Global growth of sheetTransport -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

lemma Core.seg {z w : ℂ} (h : Core L H z) (hw : dist w z ≤ exp (-(H+1))) :
    segment ℝ z w ⊆ Base L :=
  ((convex_ball z _).segment_subset (mem_ball_self (exp_pos _))
    (hw.trans_lt (exp_lt_exp.mpr (by linarith)))).trans h.ball

lemma core_compact_pt (A : Cover L) (J : ℝ) :
    IsCompact {x : A.Pt (algebraMap k ℂ) | Core L J (A.z x)} := by
  have h : IsCompact {z : Base L | Core L J z} := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert Core.compact L J using 1
    ext
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy, fun hz => ⟨⟨_,Core.mem hz⟩,hz,rfl⟩⟩
  exact (A.isProperMap_proj _).isCompact_preimage h

namespace Build

lemma cap (J : ℝ) {ι : Type*} [Fintype ι] (basis : ι → A) :
    ∃ B, 0 ≤ B ∧ ∀ x : A.Pt (algebraMap k ℂ), Core L J (A.z x) →
      ∀ i, ‖x (basis i)‖ ≤ exp B := by
  obtain ⟨B,h⟩ := (core_compact_pt A J).exists_bound_of_continuousOn
    (continuous_pi fun i => Sol.continuous_apply (basis i)).continuousOn
  exact ⟨max B 0, le_max_right .., fun x hx i => (norm_le_pi_norm (fun i => x (basis i)) i).trans
    ((h x hx).trans ((le_max_left ..).trans (OAI.Analysis.self_le_exp _)))⟩

lemma double {x : ℝ} : exp x + exp x ≤ exp (x+1) := by
  rw [← mul_two, exp_add]
  gcongr
  linarith [add_one_le_exp 1]

lemma dist_exp {z w : ℂ} {x : ℝ} (hz : ‖z‖ ≤ exp x) (hw : ‖w‖ ≤ exp x) :
    dist z w ≤ exp (x+1) := by
  rw [dist_eq_norm]
  exact (norm_sub_le ..).trans ((add_le_add hz hw).trans double)

lemma norm_slot (p : Point A Z) (x : p.Sheets) (b : A) (q : ℂ)
    (hH : 0 ≤ H) (hp : Core L H p.z) (hq : ‖q‖ ≤ exp H)
    (hc : ∀ y : A.Pt (algebraMap k ℂ), Core L (H+1) (A.z y) → ‖y b‖ ≤ exp B)
    (j r : ℕ) :
    ‖slot x.val b q j r‖ ≤ exp (B + j*(H+1+1) + r*(H+1)) := by
  have h : Disk p.z (H+1) (B + j*(H+1+1)) (fun z => Ride p x z b * (z-q)^j) := by
    intro z hz
    have hw := hp.near hH hz
    refine ⟨(analytic_ride p x b (hp.seg hz)).mul (by fun_prop), ?_⟩
    rw [norm_mul, norm_pow, ← dist_eq_norm, exp_add B, exp_natCast_mul]
    gcongr
    · exact hc _ (by rw [Ride, A.z_directSection x hw.mem]; exact hw)
    · exact dist_exp hw.1 (hq.trans (by gcongr; linarith))
  have t := h.cauchy r
  rw [tcoeff_scalar, taylorSeries_fun_mul (analytic_ride p x b (seg_self _)),
    series_ride, taylorSeries_fun_pow, taylorSeries_fun_sub, taylorSeries_fun_id,
    taylorSeries_const, add_sub_assoc, ← map_sub] at t
  · rw [slot, x.property]; exact t
  all_goals fun_prop

lemma norm_sum_exp {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ exp B) :
    ‖∑ i ∈ s, f i‖ ≤ exp (s.card + B) := by
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, exp_add]
  gcongr
  exact OAI.Analysis.self_le_exp _

lemma pow_max {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (h : m ≤ n) :
    x^m ≤ max 1 (x^n) := by
  rcases le_total x 1 with hx'|hx'
  · exact (pow_le_one₀ hx hx').trans (le_max_left ..)
  · exact (pow_le_pow_right₀ hx' h).trans (le_max_right ..)

variable [Fintype Z] [DecidableEq Z]

structure GrowthBound (A : Cover L) (Z : Type u) [Fintype Z] [DecidableEq Z] (H J B : ℝ) : Prop where
  nonneg : 0 ≤ B
  one_le : 1 ≤ H
  bound {p : Point A Z} {q : ℂ} (D : ℕ) {w : Point A Z}
      (hp : Core L H p.z) (hq : ‖q‖ ≤ exp H) (hw : Core L J w.z) :
    ‖sheetTransport p q D w‖ ≤ exp (B + 20*H*D) * max 1 (dist w.z p.z ^ (2*D))

omit [Fintype Z] in
lemma sheetTransport_col (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (j : Fin D) :
    (sheetTransport p q D w).submatrix id (Prod.mk j) =
      mix p w (fun x y => sheet x.val y.val q D j 0) := rfl

lemma sky (A : Cover L) (H J : ℝ) (hH : 1 ≤ H) :
    ∃ B, 0 ≤ B ∧ ∀ (Z : Type u) [Fintype Z] [DecidableEq Z], GrowthBound A Z H J B := by
  obtain ⟨S,hS,cS⟩ := cap (H+1) (A.traceDual A.basis)
  obtain ⟨T,hT,cT⟩ := cap J A.basis
  let B := max (log A.deg + A.deg + S + T) 0
  refine ⟨B, le_max_right .., fun Z _ _ => ⟨le_max_right ..,hH,?_⟩⟩
  intro p q D w hp hq hw
  let d := log (max 1 (dist w.z p.z ^ (2*D)))
  have hd : exp d = max 1 (dist w.z p.z ^ (2*D)) := exp_log (by positivity)
  have est (x : p.Sheets) (y : w.Sheets) (j : Fin D) (b : Fin A.deg) (r : ℕ) (hr : r < 2*D) :
      ‖slot x.val (A.traceDual A.basis b) q j r *
        slot y.val (A.basis b) (A.z x.val) r 0‖ ≤ exp ((S+10*H*D)+(T+d)) := by
    rw [norm_mul, exp_add]; gcongr
    · refine (norm_slot p x _ q (by linarith) hp hq (fun a ha => cS a ha b) j r).trans ?_
      have hj : (j.val : ℝ) < D := by exact_mod_cast j.isLt
      have : (r : ℝ) < 2*D := by exact_mod_cast hr
      rw [exp_le_exp]
      nlinarith only [this, hj, hH, Nat.cast_nonneg (α := ℝ) D]
    · rw [slot_eq, seat_zero, show y.val A.t = w.z from y.property, x.property,
        norm_mul, norm_pow, ← dist_eq_norm, exp_add, hd]
      exact mul_le_mul (cT _ (by rw [y.property]; exact hw) b)
        (pow_max dist_nonneg hr.le) (by positivity) (by positivity)
  have est' (x : p.Sheets) (y : w.Sheets) (j : Fin D) :
      ‖sheet x.val y.val q D j 0‖ ≤ exp (A.deg + (2*D + ((S+10*H*D)+(T+d)))) := by
    simpa only [sheet, Finset.card_univ, Finset.card_range, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat] using norm_sum_exp (s := Finset.univ) fun b _ =>
        norm_sum_exp fun r hr => est x y j b r (Finset.mem_range.mp hr)
  refine (norm_cols_exp (T := sheetTransport p q D w) fun j =>
    (congrArg norm (sheetTransport_col p q D w j)).le.trans (norm_mix p w _ (fun x y => est' x y j))).trans ?_
  rw [← hd, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) D),
    Nat.cast_nonneg (α := ℝ) D,
    show log A.deg + A.deg + S + T ≤ B from le_max_left ..]

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
end

end

section

/-! # Local estimates via disks -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

namespace Build

lemma hd_mul {H : ℝ} (h : 1 ≤ H) (D : ℕ) : D ≤ H*(D : ℝ) :=
  le_mul_of_one_le_left (by positivity) h

variable [Fintype Z] [DecidableEq Z] {p w : Point A Z} {q : ℂ}

lemma GrowthBound.disk (s : GrowthBound A Z H J B) (hJ : H+1 ≤ J)
    (hp : Core L H p.z) (hq : ‖q‖ ≤ exp H) (D : ℕ) (hw : Core L H w.z) :
    Disk w.z (H+1) (B+30*H*D) (fun z => sheetTransport p q D (w.move z)) := by
  intro z hz
  refine ⟨analytic_sheetTransport _ _ _ _ (hw.seg hz), ?_⟩
  have hH := s.one_le
  have ht := hw.near (by linarith) hz
  refine (s.bound D hp hq (w := w.move z)
    (by rw [w.move_z ht.mem]; exact ht.mono hJ)).trans ?_
  have h : dist z p.z ≤ exp (H+1+1) :=
    dist_exp ht.1 (hp.mono (by linarith)).1
  rw [w.move_z ht.mem]
  calc
    _ ≤ exp (B+20*H*D) * exp (H+1+1) ^ (2*D) := by
        gcongr
        exact max_le (one_le_pow₀ (one_le_exp_iff.mpr (by linarith)))
          (pow_le_pow_left₀ dist_nonneg h _)
    _ ≤ _ := by
        rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
        push_cast
        linarith [hd_mul hH D]

lemma rows_disk {D : ℕ} {c : ℂ} {r b : ℝ}
    {T : Matrix (Fin D × Z) (Fin D × Z) ℂ}
    {f : ℂ → Matrix Z (Fin D × Z) ℂ}
    (hr : 0 ≤ r) (h : Disk c r b f)
    (he : ∀ (i j : Fin D × Z), coeff i.1.val (taylorSeries c (fun z => f z i.2 j)) = T i j) :
    ‖T‖ ≤ exp (D + (b + D*r)) := by
  refine norm_rows_exp (fun i => ?_)
  have e : tcoeff f c i.val = T.submatrix (Prod.mk i) id := by
    ext a j
    rw [tcoeff_apply h.analytic]
    exact he (i,a) j
  rw [← e]
  refine (h.cauchy _).trans ?_
  gcongr
  exact i.isLt.le

lemma GrowthBound.norm_trip (s : GrowthBound A Z H J B) (hJ : H+1 ≤ J)
    (hp : Core L H p.z) (hw : Core L H w.z) (D : ℕ) :
    ‖exactTransport p w D‖ ≤ exp (B+40*H*D) := by
  have hH := s.one_le
  refine (rows_disk (by linarith) (s.disk hJ hp hw.1 D hw) (coeff_exactTransport p w D)).trans ?_
  rw [exp_le_exp]
  linarith [hd_mul hH D]

end Build

lemma Vertex.win {P : Vertex A Z} (hH : 1 ≤ H)
    (hp : Core L H P.z) (hp' : ‖P.slope‖ ≤ exp H)
    {s} (hs : ‖s‖ ≤ exp (-(4*H))) :
    Core L (H+1) (P.atZ s).z ∧ segment ℝ P.z (P.path s) ⊆ Base L := by
  have h : dist (P.path s) P.z ≤ exp (-(H+1)) := by
    rw [dist_eq_norm, path, add_sub_cancel_left, norm_mul]
    refine (mul_le_mul hs hp' (norm_nonneg _) (exp_nonneg _)).trans ?_
    rw [← exp_add, exp_le_exp]; linarith
  have k := hp.near (by linarith) h
  rw [show P.atZ s = P.move (P.path s) from rfl, P.move_z k.mem]
  exact ⟨k,hp.seg h⟩

namespace Build.GrowthBound
variable [Fintype Z] [DecidableEq Z] {P Q : Vertex A Z}

lemma arc (u : GrowthBound A Z (H+1) J B) (hJ : H+1+1 ≤ J) (hH : 1 ≤ H)
    (hp : Core L H P.z) (hq : Core L H Q.z)
    (hp' : ‖P.slope‖ ≤ exp H) (hq' : ‖Q.slope‖ ≤ exp H)
    (D M : ℕ) {S : ℝ} (hS : 10*H ≤ S) {s} (hs : ‖s‖ ≤ exp (-S)) :
    ‖(trip P Q D M).map (Polynomial.eval s) - exactTransport (P.atZ s) (Q.atZ s) D‖ ≤
      exp (B+100*H*D + (5*H-S)*(M+1)) := by
  let f z := exactTransport (P.atZ z) (Q.atZ z) D
  have h : Disk 0 (4*H) (B+40*(H+1)*D) f := by
    intro z hz
    rw [dist_zero_right] at hz
    have a := Vertex.win hH hp hp' hz
    have b := Vertex.win hH hq hq' hz
    exact ⟨analytic_arc _ _ _ a.2 b.2,u.norm_trip hJ a.1 b.1 D⟩
  have e : (trip P Q D M).map (Polynomial.eval s) =
      ∑ k ∈ Finset.range (M+1), (s-0)^k • tcoeff f 0 k := by
    ext i j
    rw [Matrix.map_apply, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (trip_degree ..)), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [trip, Matrix.of_apply, coeff_trunc, ite_eq_left (Finset.mem_range.mp hk),
        Matrix.smul_apply, tcoeff_apply h.analytic, smul_eq_mul, sub_zero]
    exact mul_comm ..
  rw [e]
  refine (h.tail (s := S) (by linarith) (by rwa [dist_zero_right]) (M+1)).trans ?_
  rw [exp_le_exp]
  push_cast
  linarith [hd_mul hH D, hd_mul hH M]

end Build.GrowthBound
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
end

end

/-! # Accuracy on very short steps; TransportEstimates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

namespace Build

variable [Fintype Z] [DecidableEq Z]

def bar (Z : Type u) [DecidableEq Z] (D : ℕ) (q z : ℂ) : Matrix Z (Fin D × Z) ℂ :=
  .of fun a j => if a = j.2 then (z-q)^j.1.val else 0

lemma norm_bar (D : ℕ) {q z : ℂ} (h : dist z q ≤ 1) :
    ‖bar Z D q z‖ ≤ exp D := by
  rw [← add_zero (D : ℝ)]
  refine norm_cols_exp fun j => ?_
  have e : (bar Z D q z).submatrix id (Prod.mk j) =
      (z-q)^j.val • (1 : Matrix Z Z ℂ) := by
    ext; simp [bar, Matrix.one_apply]
  rw [e, norm_smul, norm_pow, ← dist_eq_norm, exp_zero]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ dist_nonneg h)).trans
      Matrix.l2_opNorm_one_le

lemma analytic_bar (D : ℕ) (q z : ℂ) : AnalyticAt ℂ (bar Z D q) z := by
  refine Leakage.analyticAt_l2.mpr fun i j => ?_
  simp only [bar, Matrix.of_apply]
  split_ifs <;> fun_prop

variable {p q : Point A Z}

def gap (p q : Point A Z) (D : ℕ) (z : ℂ) :=
  sheetTransport p q.z D (p.move z) - bar Z D q.z z

open Filter
lemma coeff_gap (hq : segment ℝ p.z q.z ⊆ Base L) (he : p.move q.z = q)
    (D : ℕ) (i j : Fin D × Z) :
    coeff i.1.val (taylorSeries q.z (fun z => gap p q D z i.2 j)) =
      (exactTransport p q D - 1) i j := by
  have ev := p.eventually_move_move hq
  rw [he] at ev
  simp only [gap, Matrix.sub_apply]
  rw [taylorSeries_fun_sub (analytic_air_entry _ _ _ _ hq _ _)
    (Leakage.analyticAt_l2.mp (analytic_bar _ _ _) _ _), map_sub, ← coeff_exactTransport]
  congr 1
  · rw [taylorSeries_congr (show (fun z => sheetTransport p q.z D (p.move z) i.2 j) =ᶠ[nhds q.z]
         (fun z => sheetTransport p q.z D (q.move z) i.2 j) from ev.mono fun z hz => by simp only [hz])]
  · simp only [bar, Matrix.of_apply]
    split_ifs with h
    · rw [taylorSeries_fun_pow (by fun_prop), taylorSeries_fun_sub_center]
      simp [coeff_X_pow, Matrix.one_apply, Prod.ext_iff, h, Fin.ext_iff]
    · simp [Prod.ext_iff, h]

lemma GrowthBound.short (hA : 0 < A.deg) (u : GrowthBound A Z (H+1) J B)
    (hJ : H+1+1 ≤ J) (hH : 1 ≤ H)
    (hp : Core L H p.z) (hq : dist q.z p.z ≤ exp (-1000*H))
    (he : p.move q.z = q) (D : ℕ) :
    ‖exactTransport p q D - 1‖ ≤ exp (B+2 - H*D) := by
  have hp' := hp.mono (show H ≤ H+1 by linarith)
  have hq' : dist q.z p.z ≤ exp (-(H+1)) := hq.trans (exp_le_exp.mpr (by linarith))
  have h : Disk p.z (H+1+1) (B+30*(H+1)*D+1) (gap p q D) := by
    intro z hz
    obtain ⟨ha,hb⟩ := u.disk hJ hp' (hp.near (by linarith) hq').1 D hp' z hz
    refine ⟨ha.sub (analytic_bar ..), (norm_sub_le ..).trans ((add_le_add hb ((norm_bar D ?_).trans
      (exp_le_exp.mpr (by linarith [hd_mul hH D,u.nonneg])))).trans double)⟩
    exact (dist_triangle z p.z q.z).trans ((add_le_add (hz.trans (exp_le_exp.mpr (by linarith)))
      (dist_comm p.z q.z ▸ hq')).trans (double.trans (exp_le_one_iff.mpr (by linarith))))
  have hv (k : ℕ) (hk : k < 2*D) : tcoeff (gap p q D) p.z k = 0 :=
    Matrix.ext fun a b => (tcoeff_apply h.analytic k a b).trans (principal hA p q.z D a b k hk)
  have h2 : Disk q.z (1000*H) (B+2 - 1500*H*D) (gap p q D) := by
    intro z hz
    rw [← neg_mul] at hz
    have dz : dist z p.z ≤ exp (-(999*H)) := (dist_triangle ..).trans
      ((add_le_add hz hq).trans (double.trans (exp_le_exp.mpr (by linarith))))
    refine ⟨(h z (dz.trans (exp_le_exp.mpr (by linarith)))).1,
      (h.high (by linarith) dz _ hv).trans (exp_le_exp.mpr ?_)⟩
    push_cast
    linarith [hd_mul hH D]
  exact (rows_disk (by linarith) h2 (coeff_gap (hp.seg hq') he D)).trans
    (exp_le_exp.mpr (by linarith [hd_mul hH D]))

end Build
open Build

theorem TransportEstimates.of_estimates : TransportEstimates.{u} where
  laws hA := Build.laws hA
  bounds {k _ _ L A} hA H J hH := by
    obtain ⟨B,hB,s⟩ := sky.{u} A (H+1) (max J (H+1+1)) (by linarith)
    refine ⟨B+2,by positivity, fun Z _ _ => ?_⟩
    have e : H ≤ H+1 := by linarith
    specialize s Z
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q D w hp hq hw
      refine (s.bound D (hp.mono e) (hq.trans (exp_le_exp.mpr e))
        (hw.mono (le_max_left ..))).trans ?_
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hd_mul hH D]))
        (by positivity)
    · intro p q D hp hq
      refine (s.norm_trip (le_max_right ..) (hp.mono e) (hq.mono e) D).trans ?_
      rw [exp_le_exp]
      linarith [hd_mul hH D]
    · intro p q D hp hq he
      exact s.short hA (le_max_right ..) hH hp hq he D
    · intro P Q D M hp hq hp' hq' S hS z hz
      refine (s.arc (le_max_right ..) hH hp hq hp' hq' D M hS hz).trans ?_
      rw [exp_le_exp]
      linarith [hd_mul hH D]

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
