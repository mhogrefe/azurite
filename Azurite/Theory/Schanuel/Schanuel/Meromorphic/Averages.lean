/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Meromorphic/Averages.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Meromorphic.Transport
import Azurite.Theory.Schanuel.Curves.RCost.TaylorSplit
public import Azurite.Theory.Schanuel.Curves.Taylor.Analytic

set_option linter.all false -- as in the upstream build

section

/-! # Gate when basepoints coincide; marking operations -/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

open PowerSeries

lemma Point.good (p : Point A Z) :
    L.d.eval₂ (algebraMap k ℂ) p.z ≠ 0 :=
  mt (L.mem_poles ..).mpr p.base.property

namespace Build

private lemma convolution {i d : ℕ} (hi : i < d) (F G H : ℂ⟦X⟧) :
    ∑ r ∈ Finset.range d, coeff r (F * H) * coeff i (G * X ^ r) =
      coeff i (G * F * H) := by
  rw [← Finset.sum_range_add_sum_Ico _ hi]
  rw [mul_assoc G, mul_comm G (F * H), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_zero (s := Finset.Ico ..), add_zero]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [coeff_mul_X_pow', ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · intro k hk
    rw [coeff_mul_X_pow', ite_eq_right (Nat.not_le_of_lt (Finset.mem_Ico.mp hk).1), mul_zero]

open scoped Classical in
lemma sheet_same (p : Point A Z) (x y : p.Sheets) (q : ℂ) (D j i : ℕ) (hi : i < 2*D) :
    sheet x.val y.val q D j i =
      if y = x then coeff i ((X + C (p.z-q)) ^ j) else 0 := by
  have dot : ∑ b : Fin A.deg, A.taylor y.val (A.basis b) *
      A.taylor x.val (A.traceDual A.basis b) = if y = x then 1 else 0 :=
    (A.isSplitting p.good).taylor.dot A.basis y x
  simp only [sheet, slot, x.property, y.property, sub_self, map_zero, add_zero,
    convolution hi, ← map_sum, ← Finset.sum_mul]
  rw [dot]
  split <;> simp

variable [DecidableEq Z]

lemma wave_same (hA : 0 < A.deg) (p : Point A Z) (q : ℂ) (D j i : ℕ) (hi : i < 2*D) :
    wave p p q D j i =
      coeff i ((X + C (p.z-q)) ^ j) • (1 : Matrix Z Z ℂ) := by
  classical
  have card : Fintype.card p.Sheets = A.deg := (A.isSplitting p.good).card
  simp [wave, sheet_same p _ _ q D j i hi, ite_smul, card, ← Nat.cast_smul_eq_nsmul ℂ,
    show (A.deg : ℂ) ≠ 0 by exact_mod_cast hA.ne']

end Build

def Point.relabel (p : Point A Z) (e f : Perm Z) : Point A Z :=
  ⟨p.base, fun x => f * p.mark x * e⁻¹⟩

lemma Point.relabel_one (p : Point A Z) (f : Perm Z) :
    p.relabel 1 f = p.shift f := by simp [relabel, shift]

lemma Point.shift_one (p : Point A Z) : p.shift 1 = p := by simp [shift]

lemma relabel_entry [DecidableEq Z]
    (e f g r s : Perm Z) (a b : Z) :
    ((g * r * e⁻¹) * (f * s * e⁻¹)⁻¹).pmat ℂ (g a) (f b) =
      (r * s⁻¹).pmat ℂ a b := by
  simp [Equiv.pmat_apply']
  rfl

namespace Build
variable [DecidableEq Z]

lemma wave_relabel_apply
    (p w : Point A Z) (e f g : Perm Z) (q : ℂ) (D j i : ℕ) (a b : Z) :
    wave (p.relabel e f) (w.relabel e g) q D j i (g a) (f b) =
      wave p w q D j i a b := by
  simp only [Point.relabel, wave, Matrix.sum_apply, Matrix.smul_apply, relabel_entry]
  rfl
end Build

open Build
variable [DecidableEq Z]

lemma sheetTransport_shift [Fintype Z] (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (g : Perm Z) :
    sheetTransport p q D (w.shift g) = g.pmat ℂ * sheetTransport p q D w := by
  rw [Equiv.pmat_mul]
  ext a ⟨j,b⟩
  simpa [Point.relabel_one, Point.shift_one] using!
    wave_relabel_apply p w 1 1 g q D j 0 (g.symm a) b

lemma exactTransport_self (hA : 0 < A.deg) (p : Point A Z) (D : ℕ) :
    exactTransport p p D = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change wave p p p.z D j i a b = _
  rw [wave_same hA _ _ _ _ _ (by omega)]
  by_cases h : i = j <;> simp [coeff_X_pow, Matrix.one_apply, h]
  exact fun _ h' => h (Fin.ext h')

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
end

end

section

/-!
# Sheet formula in varying scalar ring

`seat` and `join` implement `slot` and `sheet`. Inputs are section
evaluations in an arbitrary ring (not necessarily an algebra; not
even assumed linear).
-/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open PowerSeries

section
variable {R S : Type*} [CommRing R] [CommRing S]

def seat (x : A → R) (b : A) (q : R) (j i : ℕ) : R :=
  coeff i (mk (fun n => x (A.hasse n b)) * (X + C (x A.t - q)) ^ j)

def join (x y : A → R) (q : R) (D j i : ℕ) : R :=
  ∑ b : Fin A.deg, ∑ r ∈ Finset.range (2*D),
    seat x (A.traceDual A.basis b) q j r * seat y (A.basis b) (x A.t) r i

variable (x y : A → R) (q : R)

lemma map_seat (b : A) (j i : ℕ) (f : R →+* S) :
    f (seat x b q j i) = seat (f ∘ x) b (f q) j i := by
  have e : map f (mk (fun n => x (A.hasse n b))) =
      mk (fun n => (f ∘ x) (A.hasse n b)) := by ext; simp
  rw [seat, seat, ← coeff_map, map_mul, e]
  simp

lemma map_join (D j i : ℕ) (f : R →+* S) :
    f (join x y q D j i) = join (f ∘ x) (f ∘ y) (f q) D j i := by
  simp [join, map_seat]

lemma seat_base (b : A) (i : ℕ) : seat x b q 0 i = x (A.hasse i b) := by
  simp [seat]

lemma seat_zero (b : A) (j : ℕ) : seat x b q j 0 = x b * (x A.t - q) ^ j := by
  simp [seat, coeff_zero_eq_constantCoeff]

lemma seat_rec (b : A) (j i : ℕ) :
    seat x b q (j+1) i =
      (if 1 ≤ i then seat x b q j (i-1) else 0) + seat x b q j i * (x A.t - q) := by
  have c (f : R⟦X⟧) : coeff i (f * X) = if 1 ≤ i then coeff (i-1) f else 0 := by
    simpa using coeff_mul_X_pow' f 1 i
  rw [seat, pow_succ, ← mul_assoc, mul_add, map_add, coeff_mul_C, c]
  rfl
end

variable [Algebra k ℂ]

lemma slot_eq (x : A.Pt (algebraMap k ℂ)) (b : A) (q j i) :
    slot x b q j i = seat x b q j i := by
  have hx : A.taylor x b = mk (fun n => x (A.hasse n b)) := by ext; simp [Cover.coeff_taylor]
  rw [slot, hx]
  rfl

lemma sheet_eq (x y : A.Pt (algebraMap k ℂ)) (q D j i) :
    sheet x y q D j i = join x y q D j i := by
  simp_rw [sheet, slot_eq]; rfl

/-- Germ of the sheet-level gate along any deformation of the input sheets. -/
lemma jet_sheet {x y : ℂ → A.Pt (algebraMap k ℂ)} {q : ℂ → ℂ} {z : ℂ}
    (hx : ∀ b, AnalyticAt ℂ (fun s => x s b) z)
    (hy : ∀ b, AnalyticAt ℂ (fun s => y s b) z) (hq : AnalyticAt ℂ q z)
    (D j i : ℕ) :
    AnalyticAt ℂ (fun s => sheet (x s) (y s) (q s) D j i) z ∧
    taylorSeries z (fun s => sheet (x s) (y s) (q s) D j i) =
      join (fun b => taylorSeries z (fun s => x s b))
        (fun b => taylorSeries z (fun s => y s b)) (taylorSeries z q) D j i := by
  let R := analyticAtSubalgebra z
  let g : R := join (fun b : A => (⟨_,hx b⟩ : R)) (fun b => ⟨_,hy b⟩) ⟨_,hq⟩ D j i
  have : g.val = fun s => sheet (x s) (y s) (q s) D j i := by
    funext s
    rw [sheet_eq]
    exact map_join _ _ _ _ _ _ ((Pi.evalRingHom _ s).comp R.val.toRingHom)
  rw [← this]
  exact ⟨g.property, map_join _ _ _ _ _ _ (taylorSeriesHom z).toRingHom⟩

lemma join_air_coeff (x y : A.Pt (algebraMap k ℂ)) (q D j i) :
    coeff i (join (C ∘ x) (A.taylor y) (C q) D j 0) =
      sheet x y q D j i := by
  have h (b : A) (r) :
      coeff i (seat (A.taylor y) b (C (A.z x)) r 0) =
        slot y b (A.z x) r i := by
    rw [seat_zero, Cover.taylor_t, slot, map_sub]
    congr 3
    abel
  simp only [join, ← map_seat, sheet, map_sum, coeff_C_mul]
  simp_rw [Function.comp_apply, show x A.t = A.z x from rfl, h, slot_eq]

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
end

end

/-! # Averaging worksheets and jets on the marked surface -/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open PowerSeries

abbrev Ride (p : Point A Z) (x : p.Sheets) (z : ℂ) := A.directSection p.base x z

lemma ride_self (p : Point A Z) (x : p.Sheets) : Ride p x p.z = x.val := by simp [Ride, Point.z]

lemma analytic_ride (p : Point A Z) (x : p.Sheets) (b : A) {t : ℂ}
    (h : segment ℝ p.z t ⊆ Base L) :
    AnalyticAt ℂ (fun z => Ride p x z b) t :=
  A.analytic_directSection (x := p.base) x h b

lemma seg_self (p : Point A Z) : segment ℝ p.z p.z ⊆ Base L := by
  simp [p.base.property, Point.z]

lemma series_ride (p : Point A Z) (x : p.Sheets) (b : A) :
    taylorSeries p.z (fun z => Ride p x z b) = A.taylor x.val b := by
  rw [A.taylorSeries_eq_taylor _ (fun a => analytic_ride p x a (seg_self p)), ride_self]
  exact ((isOpen_U _).eventually_mem p.base.property).mono fun _ h =>
    A.z_directSection (x := p.base) x h

variable [DecidableEq Z]

def mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) : Matrix Z Z ℂ :=
  (A.deg : ℂ)⁻¹ • ∑ x, ∑ y,
    f x y • (w.mark y * (p.mark x)⁻¹).pmat ℂ

lemma mix_band (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) :
    mix p w f ∈ Band p w := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro x _
  apply Submodule.sum_mem
  intro y _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨x,y,rfl⟩

lemma wave_move (p w : Point A Z) (a b q : ℂ) (D j i : ℕ) :
    wave (p.move a) (w.move b) q D j i =
      mix p w (fun x y => sheet (Ride p x a) (Ride w y b) q D j i) := by
  unfold wave mix
  congr 1
  let E : p.Sheets ≃ (p.move a).Sheets := A.monodromy (direct p.base _)
  let F : w.Sheets ≃ (w.move b).Sheets := A.monodromy (direct w.base _)
  symm
  refine Fintype.sum_equiv E _ _ fun x => Fintype.sum_equiv F _ _ fun y => ?_
  change _ = _ • (w.mark (F.symm (F y)) * (p.mark (E.symm (E x)))⁻¹).pmat ℂ
  rw [E.symm_apply_apply, F.symm_apply_apply]
  rfl

lemma mix_apply (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) (a b : Z) :
    mix p w f a b = (A.deg : ℂ)⁻¹ *
      ∑ x, ∑ y, (w.mark y * (p.mark x)⁻¹).pmat ℂ a b * f x y := by
  simp [mix, Matrix.sum_apply, mul_comm]

lemma jet_mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ → ℂ) {z}
    (hf : ∀ x y, AnalyticAt ℂ (f x y) z) (a b : Z) :
    AnalyticAt ℂ (fun t => mix p w (fun x y => f x y t) a b) z ∧
    ∀ n, coeff n (taylorSeries z (fun t => mix p w (fun x y => f x y t) a b)) =
      mix p w (fun x y => coeff n (taylorSeries z (f x y))) a b := by
  simp only [mix_apply]
  constructor
  · fun_prop
  intro n
  rw [taylorSeries_const_mul, coeff_C_mul, taylorSeries_fun_sum, map_sum]
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [taylorSeries_fun_sum, map_sum]
    · simp only [taylorSeries_const_mul, coeff_C_mul]
    · intros; fun_prop
  · intros; fun_prop

def lift (p : Point A Z) (x : p.Sheets) (α : ℂ → ℂ) (z : ℂ) (a : A) : ℂ⟦X⟧ :=
  taylorSeries z (fun t => Ride p x (α t) a)

lemma jet_wave (p w : Point A Z) (D j i : ℕ) (a b : Z)
    {α β q : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ α z) (hb : AnalyticAt ℂ β z) (hq : AnalyticAt ℂ q z)
    (hα : segment ℝ p.z (α z) ⊆ Base L) (hβ : segment ℝ w.z (β z) ⊆ Base L) :
    let g := fun t => wave (p.move (α t)) (w.move (β t)) (q t) D j i a b
    AnalyticAt ℂ g z ∧
    ∀ n, coeff n (taylorSeries z g) = mix p w (fun x y => coeff n
      (join (lift p x α z) (lift w y β z) (taylorSeries z q) D j i)) a b := by
  simp only [wave_move]
  have H (x : p.Sheets) (y : w.Sheets) := jet_sheet
    (x := fun t => Ride p x (α t)) (y := fun t => Ride w y (β t))
    (fun c => (analytic_ride p x c hα).comp ha)
    (fun c => (analytic_ride w y c hβ).comp hb) hq D j i
  obtain ⟨hg, e⟩ := jet_mix p w _ (fun x y => (H x y).1) a b
  refine ⟨hg, fun n => ?_⟩
  rw [e]
  simp_rw [fun x y => (H x y).2]
  rfl

lemma analytic_air_entry (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    {z : ℂ} (hz : segment ℝ w.z z ⊆ Base L) (a : Z) (b : Fin D × Z) :
    AnalyticAt ℂ (fun t => sheetTransport p q D (w.move t) a b) z := by
  simpa using! (jet_wave p w D b.1 0 a b.2
    analyticAt_const analyticAt_id (q := fun _ => q) analyticAt_const (seg_self p) hz).1

lemma coeff_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    (a : Z) (b : Fin D × Z) (n : ℕ) :
    coeff n (taylorSeries w.z (fun t => sheetTransport p q D (w.move t) a b)) =
      wave p w q D b.1 n a b.2 := by
  have ex (x : p.Sheets) : lift p x (fun _ => p.z) w.z = C ∘ x.val := by
    funext c; simp only [lift, ride_self, taylorSeries_const, Function.comp_apply]
  have ey (y : w.Sheets) : lift w y id w.z = A.taylor y.val := by
    funext c; exact series_ride w y c
  have h := (jet_wave p w D b.1 0 a b.2
    analyticAt_const analyticAt_id (q := fun _ => q)
      analyticAt_const (seg_self p) (seg_self w)).2 n
  simpa only [Point.move_self, ex, ey, taylorSeries_const, join_air_coeff] using! h

lemma coeff_exactTransport (p q : Point A Z) (D : ℕ) (a b : Fin D × Z) :
    coeff a.1.val (taylorSeries q.z (fun t => sheetTransport p q.z D (q.move t) a.2 b)) =
      exactTransport p q D a b := coeff_sheetTransport p q.z D q a.2 b a.1

lemma principal (hA : 0 < A.deg) (p : Point A Z) (q : ℂ) (D : ℕ)
    (a : Z) (b : Fin D × Z) (n : ℕ) (hn : n < 2*D) :
    coeff n (taylorSeries p.z (fun t => sheetTransport p q D (p.move t) a b -
      if a = b.2 then (t-q)^b.1.val else 0)) = 0 := by
  rw [taylorSeries_fun_sub (analytic_air_entry _ _ _ _ (seg_self p) a b),
    map_sub, coeff_sheetTransport, wave_same hA p q D b.1 n hn]
  · simp only [Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · rw [taylorSeries_fun_pow, taylorSeries_fun_sub,
        taylorSeries_fun_id, taylorSeries_const, map_sub, add_sub_assoc,
        smul_eq_mul, mul_one, sub_self] <;> fun_prop
    · simp
  · split_ifs <;> fun_prop

lemma jet_exactTransport (p w : Point A Z) (D : ℕ) (a b : Fin D × Z)
    {α β : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ α z) (hb : AnalyticAt ℂ β z)
    (hα : segment ℝ p.z (α z) ⊆ Base L) (hβ : segment ℝ w.z (β z) ⊆ Base L) :
    let g := fun t => exactTransport (p.move (α t)) (w.move (β t)) D a b
    AnalyticAt ℂ g z ∧
    ∀ n, coeff n (taylorSeries z g) = mix p w (fun x y => coeff n
      (join (lift p x α z) (lift w y β z) (taylorSeries z β) D b.1 a.1)) a.2 b.2 := by
  intro g
  obtain ⟨h,k⟩ := jet_wave p w D b.1 a.1 a.2 b.2 ha hb hb hα hβ
  have e : g =ᶠ[𝓝 z] (fun t => wave (p.move (α t)) (w.move (β t)) (β t) D b.1 a.1 a.2 b.2) := by
    filter_upwards [hb.continuousAt.eventually
      ((isOpen_U _).eventually_mem (hβ (right_mem_segment ..)))] with t ht
    simp only [g, exactTransport, Matrix.of_apply, w.move_z ht]
  exact ⟨h.congr e.symm, by rw [taylorSeries_congr e]; exact k⟩

end Build

def Vertex.path (P : Vertex A Z) (s : ℂ) := P.z + s * P.slope

@[simp] lemma Vertex.path_zero (P : Vertex A Z) : P.path 0 = P.z := by simp [path]

lemma Vertex.path_analytic (P : Vertex A Z) (s : ℂ) : AnalyticAt ℂ P.path s := by
  unfold Vertex.path; fun_prop

namespace Build
open PowerSeries

/-- Scalar power series whose truncations enter the trip. -/
def curl (P Q : Vertex A Z) (D j i : ℕ) (x : P.Sheets) (y : Q.Sheets) : ℂ⟦X⟧ :=
  join (lift P.toPoint x P.path 0) (lift Q.toPoint y Q.path 0)
    (taylorSeries 0 Q.path) D j i

variable [DecidableEq Z]

lemma trip_coeff (P Q : Vertex A Z) (D M : ℕ) {n : ℕ} (hn : n ≤ M)
    (a b : Fin D × Z) :
    (trip P Q D M a b).coeff n = mix P.toPoint Q.toPoint
      (fun x y => coeff n (curl P Q D b.1 a.1 x y)) a.2 b.2 := by
  rw [trip, Matrix.of_apply, coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hn)]
  exact (jet_exactTransport P.toPoint Q.toPoint D a b
    (P.path_analytic 0) (Q.path_analytic 0)
    (by rw [P.path_zero]; exact seg_self _)
    (by rw [Q.path_zero]; exact seg_self _)).2 n

lemma trip_degree (P Q : Vertex A Z) (D M : ℕ) (a b : Fin D × Z) :
    (trip P Q D M a b).natDegree ≤ M :=
  Nat.lt_succ_iff.mp (natDegree_trunc_lt ..)

lemma wave_band (p w : Point A Z) (q : ℂ) (D j i : ℕ) :
    wave p w q D j i ∈ Band p w :=
  mix_band p w _

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
