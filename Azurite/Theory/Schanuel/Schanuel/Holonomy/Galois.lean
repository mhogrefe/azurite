/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Holonomy/Galois.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Paths.GalMatrix
public import Azurite.Theory.Schanuel.Schanuel.Kummer.Displacement
public import Azurite.Theory.Schanuel.Schanuel.Holonomy.Comparison
public import Azurite.Theory.Schanuel.Schanuel.Kummer.Grading

set_option linter.all false -- as in the upstream build

/-!
# Arithmetic transports in the endpoint frames

This file builds the comparison matrices `gal1` and `gal` over ℤ₂ for
any ℂ-field symmetry σ (moving scalars into ℂ). Endpoint dots at σ-related
points need not be chosen compatibly by any topology: formula by formula,
the only coordinates that matter are Betti words in pro-paths, since the
Galois operation on those is defined functorially (Curves.Paths).

The degree behavior is given at the end of this file: scalar on
graded pieces, via cycle integrals identifying the degree-one Kummer roots.
A subsequent application will identify the action on *moment* quotients
using the same degree-one calculation, now on open paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

variable {p : Pole} {ι : Type} {σ τ : Gal(ℂ/ℚ)}

/-- Corresponding endpoints. No compatibility imposed on branches. -/
def Dot.Rel (σ : Gal(ℂ/ℚ)) (d d' : Dot p) : Prop := σ d.z = d'.z

/-- Corresponding tuples. -/
def Site.Rel (σ : Gal(ℂ/ℚ)) (s s' : Site p ι) : Prop := ∀ i, Dot.Rel σ (s i) (s' i)

variable {d d' d'' e e' e'' : Dot p} {s s' s'' : Site p ι}

namespace Dot

theorem Rel.one (σ : Gal(ℂ/ℚ)) : Rel σ 1 (1 : Dot p) := by simp [Rel]

theorem Rel.conj (h : Rel σ d d') : Sol.Conj σ d.pt d'.pt := by
  have eq : Sol.conj σ σ.commutes d.pt = d'.pt := p.inj_z h
  rw [← eq]
  exact Sol.Conj.conj σ σ.commutes d.pt

end Dot

variable (n : ℕ)

/-- Betti coordinate adjustment to incorporate endpoint markings. -/
def Dot.marking (R : Type) [CommRing R] (d : Dot p) : Ones R n :=
  ⟨p.basis.betti R n d.path, p.basis.aug_betti ..⟩

/-- Change of frame from endpoints to fixed PathBasis. -/
def gauge (R : Type) [CommRing R] (d e : Dot p) : GL (W n) R :=
  switch (d.marking n R, e.marking n R)

def toTwo : ZHat →+* ℤ_[2] := ZHat.proj Kummer.two

theorem continuous_toTwo : Continuous toTwo := ZHat.continuous_proj Kummer.two

/-- Galois transport from d→e to d'→e' in marked frames over ℤ₂. -/
def gal1 (σ : Gal(ℂ/ℚ)) (d e d' e' : Dot p) : GL (W n) ℤ_[2] :=
  (gauge n _ d' e')⁻¹ *
    GeneralLinearGroup.map toTwo
      (p.basis.galMatrix n p.basis d.pt e.pt d'.pt e'.pt σ) *
    gauge n _ d e

/-- Galois transport between sites (tensor product). -/
def gal [Fintype ι] [DecidableEq ι] (σ : Gal(ℂ/ℚ)) (s s' : Site p ι) :
    GL (Ix n ι) ℤ_[2] :=
  tensorFamily fun i => gal1 n σ (s (i,false)) (s (i,true)) (s' (i,false)) (s' (i,true))

section

variable (R : Type) [CommRing R]

theorem Dot.marking_twist (d : Dot p) (g) :
    (d.twist g).marking n R = d.marking n R * bettiUnit p R n g :=
  Subtype.ext (PathBasis.betti_trans ..)

theorem Dot.marking_one : (1 : Dot p).marking n R = 1 :=
  Subtype.ext (PathBasis.betti_refl ..)

theorem gauge_twist (d e : Dot p) (g h) :
    gauge n R (d.twist g) (e.twist h) =
      gauge n R d e * GeneralLinearGroup.map (Int.castRingHom R) (rho1 n g h) := by
  simp only [gauge, Dot.marking_twist, baseChange_rho1, ← map_mul, Prod.mk_mul_mk]

theorem gradedScaling_gauge : GradedScaling len 1 (gauge n R d e).val := gradedScaling_switch _

theorem map_gauge {S : Type} [CommRing S] (φ : R →+* S) :
    GeneralLinearGroup.map φ (gauge n R d e) = gauge n S d e := by
  rw [gauge, map_switch, gauge]
  exact congrArg _ (Prod.ext (Subtype.ext (PathBasis.map_betti ..))
    (Subtype.ext (PathBasis.map_betti ..)))

end

section
variable [Fintype ι] [DecidableEq ι]

theorem gal_eq_tensorFamily (σ : Gal(ℂ/ℚ)) (s s' : Site p ι) :
    gal n σ s s' =
      tensorFamily fun i => gal1 n σ (s (i,false)) (s (i,true)) (s' (i,false)) (s' (i,true)) := rfl

end

/-! ## Path interpretation -/

/-- Pro-path inserted between markings, as in `thru`. -/
def amid (d e : Dot p) (a : ProPath p.one p.one) : ProPath d.pt e.pt :=
  (ProPath.of d.path.symm).trans (a.trans (.of e.path))

theorem amid_of (d e : Dot p) (g : Loop p) :
    amid d e (.of g.toPath) = .of (thru d e g) := by simp [amid, thru]

theorem surjective_amid (d e : Dot p) : Function.Surjective (amid d e) := by
  intro q
  refine ⟨(ProPath.of d.path).trans (q.trans (.of e.path.symm)), ?_⟩
  simp [amid]

theorem Dot.val_inv_marking (d : Dot p) (R : Type) [CommRing R] :
    ((d.marking n R)⁻¹).val = p.basis.betti R n d.path.symm := by
  let v : Ones R n := ⟨_, p.basis.aug_betti d.path.symm⟩
  have eq : v * d.marking n R = 1 := by
    apply Subtype.ext
    change p.basis.betti _ _ _ * p.basis.betti _ _ _ = 1
    rw [← PathBasis.betti_trans]
    simp
  exact congrArg Subtype.val (eq_inv_of_mul_eq_one_left eq).symm

/-- Betti expansion of a pro-loop. -/
def proBet (p : Pole) (n : ℕ) (a : ProPath p.one p.one) : Words ℤ_[2] n :=
  p.basis.proBetti ℤ_[2] n a

theorem proBet_of (g : Loop p) : proBet p n (.of g.toPath) = bet p ℤ_[2] n g :=
  p.basis.proBetti_of _

theorem gauge_proBet (d e : Dot p) (a : ProPath p.one p.one) :
    (gauge n ℤ_[2] d e).val *ᵥ (proBet p n a).coeff =
      (p.basis.proBetti ℤ_[2] n (amid d e a)).coeff := by
  rw [gauge, switch_mulVec, amid, PathBasis.proBetti_trans, PathBasis.proBetti_trans,
    PathBasis.proBetti_of, PathBasis.proBetti_of, mul_assoc, Dot.val_inv_marking]
  rfl

theorem gal1_proBet [ProGalois] {a a'}
    (h : (amid d e a).GalRel σ (amid d' e' a')) :
    (gal1 n σ d e d' e').val *ᵥ (proBet p n a).coeff = (proBet p n a').coeff := by
  rw [gal1, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, gauge_proBet,
    p.basis.map_galMatrix_proBetti _ _ continuous_toTwo h, ← gauge_proBet, mulVec_mulVec,
    Units.inv_mul, one_mulVec]

theorem exists_gal_amid [ProGalois] (hd : Dot.Rel σ d d') (he : Dot.Rel σ e e') (a) :
    ∃ a', (amid d e a).GalRel σ (amid d' e' a') :=
  (surjective_amid d' e').exists.mp ⟨_,ProPath.galRel _ hd.conj he.conj _⟩

/-! ## Unit columns

These integral columns will be used when *all* target endpoints coincide
with their sources. At such a site there is a unit generator represented
by an explicit Betti loop. Its integral coordinates are transported, and
the comparison sends them to the standard empty vector.
-/

theorem thru_unit (d : Dot p) (g : Loop p) :
    thru d (d.twist g⁻¹) g = .refl d.pt := by
  rw [thru, Dot.path_twist, show (g⁻¹).toPath = g.toPath.symm from rfl]
  simp

theorem amid_unit (d : Dot p) (g : Loop p) :
    amid d (d.twist g⁻¹) (.of g.toPath) = .refl d.pt := by
  rw [amid_of, thru_unit, ProPath.of_refl]

theorem gal1_unit [ProGalois] (hd : Dot.Rel σ d d') (g g' : Loop p) :
    (gal1 n σ d (d.twist g⁻¹) d' (d'.twist g'⁻¹)).val *ᵥ (bet p ℤ_[2] n g).coeff =
      (bet p ℤ_[2] n g').coeff := by
  rw [← proBet_of, ← proBet_of]
  apply gal1_proBet
  rw [amid_unit, amid_unit]
  exact .refl hd.conj

theorem cmp1_unit (d : Dot p) (g : Loop p) :
    (cmp1 n d (d.twist g⁻¹)).val *ᵥ (bet p ℂ n g).coeff = Pi.single emptyW 1 := by
  rw [cmp1_bet, thru_unit, hol_refl]
  ext w
  simp [Pi.single_apply, emptyW, BWord.ext_iff]

/-- Site carries an explicit unit tuple. -/
def Site.Folds (s : Site p ι) (g : ι → Loop p) : Prop :=
  ∀ i, s (i,true) = (s (i,false)).twist (g i)⁻¹

section
variable [Fintype ι] [DecidableEq ι] {g g' : ι → Loop p}

theorem Site.Folds.gal_unit [ProGalois]
    (u : s.Folds g) (u' : s'.Folds g') (h : Site.Rel σ s s') :
    (gal n σ s s').val *ᵥ bettiTensor ℤ_[2] n g = bettiTensor ℤ_[2] n g' := by
  simp only [gal, tensorFamily_val, bettiTensor, piKronecker_mulVec]
  congr 1; funext i
  rw [u, u', gal1_unit n (h _)]

theorem Site.Folds.cmp_unit (u : s.Folds g) :
    (cmp n s).val *ᵥ bettiTensor ℂ n g = Pi.single emptyIx 1 := by
  simp only [cmp, tensorFamily_val, bettiTensor, piKronecker_mulVec, show ∀ i, _ from fun i => u i, cmp1_unit]
  ext w
  simp [piKVec, Pi.single_apply, Fintype.prod_ite_zero, emptyIx, funext_iff]

end

/-! ## Turns of a pole path -/

namespace Pole

open Kummer

variable (p)

/-- Unit function with prescribed pole coordinate difference. -/
def delta (i : Bool) : p.line.R := poleUnit p.emb i

theorem delta_unit (i) : IsUnit (p.delta i) := (poleUnit p.emb i).isUnit

theorem delta_at (x : p.C) (i) :
    x (p.delta i) = (p.equiv x : ℂ) - p.punct i := by
  simp [delta, poleUnit_val, equiv, punct]
  rfl

variable {x y : p.C}

theorem turns_path (γ : πpath x y) (i : Bool) :
    Turns (p.delta i) (.of γ) (iteratedIntegral (γ.map p.equiv.toContinuousMap) [poleForm p.punct i]) 0 := by
  induction γ using Quotient.inductionOn with
  | _ γ =>
  let q := γ.map p.equiv.continuous
  let l (s) := iteratedIntegral (.mk (q.subpath 0 s)) [poleForm p.punct i]
  have hc : Continuous l := continuous_iff_continuousAt.mpr fun s =>
    (single_deriv ..).branch_continuousAt q.continuous.continuousAt (branchAt_subpath q 0 s)
  have l0 : l 0 = 0 := by simp [l]
  have ld : l 1 - l 0 = iteratedIntegral (.mk q) [poleForm p.punct i] := by simp [l]
  change Turns _ _ (iteratedIntegral (.mk q) _) _
  rw [← ld]
  refine Turns.of_log (p.delta_unit _) γ l hc (fun s => ?_)
  rw [l0, sub_zero, delta_at, delta_at]
  unfold l
  rw [exp_single_pole, q.source]
  rfl

private theorem loop_integral (γ : πpath x x) (i : Bool) :
    iteratedIntegral (γ.map p.equiv.toContinuousMap) [poleForm p.punct i] =
      tatePeriod * (p.basis.betti ℤ 1 γ [i] : ℂ) := by
  let f : LoopChar x := .mk
    (fun γ => iteratedIntegral (γ.map p.equiv.toContinuousMap) [poleForm p.punct i]) (by
      intro γ δ
      rw [πpath.map_trans]
      exact single_trans _ _ _)
  let g : LoopChar x := .mk
    (fun γ => tatePeriod * (p.basis.betti ℤ 1 γ [i] : ℂ)) (by
      intro γ δ
      simp [PathBasis.betti_trans, Series.mul_single_letter, mul_add])
  change f γ = g γ
  congr 1
  apply p.basis.char_ext
  intro j
  change iteratedIntegral _ _ = _ * (p.basis.betti ℤ 1 _ [i] : ℂ)
  rw [p.basis_norm, PathBasis.betti_gen]
  simp [Series.X_apply, eq_comm, mul_ite]

theorem standard : Standard p.basis p.delta := by
  intro x γ i
  refine Turns.extend (p.delta_unit i) _
    ((Series.continuous_get [i]).comp p.basis.continuous_proBetti) ?_ γ
  intro g
  simp only [Function.comp_apply, PathBasis.proBetti_of,
    ← p.basis.map_betti (Int.castRingHom ℤ_[2]), Series.map_apply, Int.coe_castRingHom]
  apply Turns.transfer
  rw [zero_add]
  have h := p.turns_path g i
  rw [loop_integral] at h
  exact h

end Pole

theorem gradedScaling_gal1 [ProGalois] (hd : Dot.Rel σ d d') (he : Dot.Rel σ e e') :
    GradedScaling len (Kummer.χ σ).val (gal1 n σ d e d' e').val := by
  rw [gal1, Units.val_mul, Units.val_mul,
    ← show 1 * (Kummer.χ σ).val * 1 = (Kummer.χ σ).val by simp]
  apply GradedScaling.mul _ (gradedScaling_gauge n _)
  apply GradedScaling.mul ((gradedScaling_gauge n _).inv (one_mul _))
  intro v w h
  refine (Kummer.Standard.diagonal p.standard hd.conj he.conj n v w h).trans ?_
  split
  · subst w; rfl
  · rfl

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
