/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/MatrixAction/Intertwining.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.MatrixApprox.PiKronecker
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Spectrum
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Pattern
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Permutation
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Transmission
public import Azurite.Theory.Schanuel.Schanuel.Disk.Gauge
public import Azurite.Theory.Schanuel.Schanuel.GHZ.Walsh
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Drift
public import Azurite.Theory.Schanuel.Schanuel.ThermalSystem.TemperaturePair
import Azurite.Theory.Schanuel.Schanuel.Circuit.Tactic

set_option linter.all false -- as in the upstream build

section

/-!
# Fourth moments of sums over sites

Elementary induction for a centered scalar observable on a finite space.
Written for the analytic matrix action construction (diagonal gates become sums
of independent copies at site scale).

Construct a MatrixIso for every sitewise gate, with determinant centered
(logarithmic absolute value centered to mean zero) and controlled by
the classical site labels. Other than diagonal dials the unitary factors
are inexpensive; the dials are admissible by the replication moments.
Their fourth moments are recorded for the match proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction.Replicas

open scoped BigOperators
open Finset

variable {X : Type*} [Fintype X] [Nonempty X]

def sum (f : X → ℝ) {n : ℕ} (x : Fin n → X) : ℝ := ∑ i, f (x i)

omit [Nonempty X] in
lemma step (f : X → ℝ) (n : ℕ) (p : ℝ → ℝ) :
    (𝔼 x : Fin (n+1) → X, p (sum f x)) =
      𝔼 i, 𝔼 x : Fin n → X, p (f i + sum f x) := by
  rw [← expect_product', univ_product_univ]
  symm
  exact Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => X)) _ _ (by
    rintro ⟨i,x⟩
    simp [sum, Fin.sum_univ_succ])

lemma mean (n : ℕ) (f : X → ℝ) :
    (𝔼 x : Fin n → X, sum f x) = n * 𝔼 i, f i := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t)]
    simp [expect_add_distrib, ih]; ring

variable {f : X → ℝ} (hf : 𝔼 i, f i = 0)
include hf

lemma second (n : ℕ) :
    (𝔼 x : Fin n → X, (sum f x)^2) = n * 𝔼 i, (f i)^2 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t^2)]
    simp [add_sq, expect_add_distrib, ← mul_expect, mean, hf, ih]; ring

lemma fourth (n : ℕ) :
    (𝔼 x : Fin n → X, (sum f x)^4) =
      n * (𝔼 i, (f i)^4) + 3 * n * (n - 1 : ℝ) * (𝔼 i, (f i)^2)^2 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [step f n (fun t => t^4)]
    have poly (x y : ℝ) :
        (x+y)^4 = x^4 + 4*x^3*y + 6*x^2*y^2 + 4*x*y^3 + y^4 := by ring
    simp [poly, expect_add_distrib, ← mul_expect, ← expect_mul, mean, hf, ih, second hf]
    ring

end MatrixAction.Replicas

namespace Pattern

open Presentation Circuit Filter Alphabet Finset
open scoped BigOperators Topology

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q]

def boxAvg [Finite X] (d : X → ℝ) : ℝ :=
  letI := Fintype.ofFinite X
  𝔼 a, d a

omit [Alphabet X] in
lemma boxAvg_eq [Fintype X] (d : X → ℝ) :
    boxAvg d = 𝔼 a, d a := by
  rename_i i
  unfold boxAvg
  rw [Subsingleton.elim (Fintype.ofFinite X) i]

abbrev screenReg (X Q : Type) [Alphabet X] [Alphabet Q] :=
  P.block X ◇ P.block Q

def siteHeart (d : X → Q → ℝ) : X × Q → ℝ :=
  fun p => d p.1 p.2 - boxAvg (fun x => 𝔼 q, d x q)

omit [Alphabet Q] in
lemma siteHeart_mean [Fintype X] [Nonempty Q] (d : X → Q → ℝ) :
    𝔼 p, siteHeart d p = 0 := by
  rw [← univ_product_univ, expect_product]
  simp [siteHeart, boxAvg_eq, expect_sub_distrib]

def gateScore (d : X → Q → ℝ) (i : ι) (p : P.screenReg X Q i) : ℝ :=
  w.temp i * MatrixAction.Replicas.sum (siteHeart d) (P.zipEquiv X Q i p)

lemma gateScore_probe [Fintype X] (d : X → Q → ℝ) (i : ι) (r : ℝ → ℝ) :
    (𝔼 p, r (P.gateScore d i p)) =
      𝔼 x : P.Sites i → X × Q, r (w.temp i * MatrixAction.Replicas.sum (siteHeart d) x) := by
  exact Fintype.expect_equiv (show P.screenReg X Q i ≃ (P.Sites i → X × Q) from
    P.zipEquiv X Q i) _ _ (fun _ => rfl)

lemma gateScore_mean (d : X → Q → ℝ) (i : ι) : 𝔼 p, P.gateScore d i p = 0 := by
  let := Fintype.ofFinite X
  rw [gateScore_probe P d i (fun x => x), ← mul_expect, MatrixAction.Replicas.mean,
    siteHeart_mean, mul_zero, mul_zero]

lemma gateScore_second [Fintype X] (te : w.temp = w.eps) (d : X → Q → ℝ) :
    Tendsto (fun i => 𝔼 p, P.gateScore d i p ^ 2) w.U
      (𝓝 (2 / (P.k^2 * Real.log P.k) * 𝔼 p, siteHeart d p ^ 2)) := by
  refine (P.law.mul_const _).congr fun i => ?_
  rw [gateScore_probe P d i (fun x => x^2)]
  simp only [mul_pow, ← mul_expect]
  rw [MatrixAction.Replicas.second (siteHeart_mean d), te, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

def rateFactor (P : Pattern w) := 2 / (P.k^2 * Real.log P.k)

lemma gateScore_fourth [Fintype X] (te : w.temp = w.eps) (d : X → Q → ℝ) :
    Tendsto (fun i => 𝔼 p, P.gateScore d i p ^ 4) w.U
      (𝓝 (3 * (P.rateFactor * 𝔼 p, siteHeart d p ^ 2)^2)) := by
  let m₂ := 𝔼 p, siteHeart d p ^ 2
  let m₄ := 𝔼 p, siteHeart d p ^ 4
  have h := ((((P.law.mul (w.eps_lim.pow 2)).mul_const (m₄ - 3*m₂^2))).add
    (((P.law.mul_const m₂).pow 2).const_mul 3))
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at h
  refine h.congr fun i => ?_
  rw [gateScore_probe P d i (fun x => x^4)]
  simp only [mul_pow, ← mul_expect]
  rw [MatrixAction.Replicas.fourth (siteHeart_mean d), te, Nat.cast_pow, Nat.cast_ofNat]
  dsimp [m₂,m₄]
  ring

lemma gateScore_admissible (te : w.temp = w.eps) (d : X → Q → ℝ) :
    MatrixIso.Admissible w.U (P.screenReg X Q).toFrame (P.gateScore d) where
  center := tendsto_const_nhds.congr (fun i => (P.gateScore_mean d i).symm)
  bdd := by
    let := Fintype.ofFinite X
    exact ⟨_, ((P.gateScore_second te d).eventually
      (ge_mem_nhds (lt_add_one _)))⟩

lemma gateScore_fourth_bdd (te : w.temp = w.eps) (d : X → Q → ℝ) :
    ∃ C, ∀ᶠ i in w.U, 𝔼 p, P.gateScore d i p ^ 4 ≤ C := by
  let := Fintype.ofFinite X
  exact ⟨_, (P.gateScore_fourth te d).eventually (ge_mem_nhds (lt_add_one _))⟩

lemma drift_eq [Fintype X] (d : X → Q → ℝ) :
    (2 / (P.k^2 * Real.log P.k) * 𝔼 p, siteHeart d p ^ 2) * Real.log P.k =
      MatrixAction.driftSq P.k d := by
  rw [mul_right_comm, ← univ_product_univ, expect_product]
  have : 2 / (P.k^2 * Real.log P.k) * Real.log P.k = 2 / P.k^2 := by
    field_simp [P.log_pos.ne', P.pos.ne']
  rw [this, MatrixAction.driftSq]
  congr 1
  simp [siteHeart, sub_sq, boxAvg_eq, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, ← expect_mul]
  ring

end Pattern

/-! ## Recentering the site matrices -/

namespace ComplexGL

open Pattern Finset
open scoped BigOperators Matrix Kronecker

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]

def drone (g : ComplexGL Q) : ℝ := Real.log ‖g.val.det‖ / Fintype.card Q

lemma det_ne (g : ComplexGL Q) : g.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse g.inv_val

lemma drone_mul (g h : ComplexGL Q) : drone (g*h) = drone g + drone h := by
  unfold drone
  rw [Units.val_mul, Matrix.det_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (det_ne g)) (norm_ne_zero_iff.mpr (det_ne h)),
    add_div]

lemma drone_single {g : ComplexGL Q} (h : g.val.det = 1) : drone g = 0 := by simp [drone, h]

lemma drone_uni {g : ComplexGL Q} (h : Uni g) : drone g = 0 := by
  have e : g.val * g.valᴴ = 1 := h.2
  have d := congrArg (fun m => ‖Matrix.det m‖) e
  simp only [Matrix.det_mul, norm_mul, Matrix.det_conjTranspose, norm_star,
    Matrix.det_one, norm_one] at d
  have : ‖g.val.det‖ = 1 := by nlinarith [norm_nonneg g.val.det]
  simp [drone,this]

lemma drone_wire (e : Q ≃ R) (g : ComplexGL Q) : drone (wire e g) = drone g := by
  have h : (wire e g).val.det = g.val.det := Matrix.det_reindex_self e g.val
  simp only [drone,h,Fintype.card_congr e]

lemma drone_kron [Nonempty Q] [Nonempty R] (g : ComplexGL Q) (h : ComplexGL R) :
    drone (g.kronecker h) = drone g + drone h := by
  unfold drone
  have e := Matrix.det_kronecker g.val h.val
  change (g.kronecker h).val.det = _ at e
  rw [e,norm_mul, norm_pow, norm_pow, Real.log_mul
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (det_ne g)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (det_ne h))),
    Real.log_pow, Real.log_pow, Fintype.card_prod, Nat.cast_mul]
  field_simp

lemma drone_wave (d : Q → ℂ) : drone (wave d) = 𝔼 i, (d i).re := by
  simp [drone,Matrix.det_diagonal,← Complex.exp_sum,Complex.norm_exp,
    Complex.re_sum, expect_eq_sum_div_card]

variable {X Y : Type} [Finite X] [Finite Y]

/-- Recentered single-site matrix. -/
def bleach (g : X → ComplexGL Q) (x : X) : Matrix Q Q ℂ :=
  Complex.exp (-(boxAvg (drone ∘ g) : ℝ)) • (g x).val

lemma bleach_mul (g h : X → ComplexGL Q) (x : X) :
    bleach (g*h) x = bleach g x * bleach h x := by
  let := Fintype.ofFinite X
  simp only [bleach,boxAvg_eq,Pi.mul_apply,Function.comp_apply,drone_mul,
    expect_add_distrib,Units.val_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Complex.exp_add]
  simp

lemma bleach_same (g : X → ComplexGL Q) (h : ∀ x, drone (g x) = 0) (x : X) :
    bleach g x = (g x).val := by simp [bleach,boxAvg,h]

lemma bleach_single (g : X → ComplexGL Q) (h : ∀ x, (g x).val.det = 1) (x : X) :
    bleach g x = (g x).val := bleach_same g (fun a => drone_single (h a)) x

lemma bleach_uni (g : X → ComplexGL Q) (h : ∀ x, Uni (g x)) (x : X) :
    bleach g x = (g x).val := bleach_same g (fun a => drone_uni (h a)) x

lemma bleach_one (x : X) : bleach (Q := Q) 1 x = 1 := bleach_uni (Q := Q) 1 (fun _ => Uni.one) x

lemma bleach_comp (e : X ≃ Y) (g : Y → ComplexGL Q) (x : X) :
    bleach (g ∘ e) x = bleach g (e x) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [bleach,boxAvg_eq,Function.comp_apply]
  rw [Fintype.expect_equiv e _ (fun y => drone (g y)) (fun _ => rfl)]

lemma bleach_spectator [Nonempty Y] (g : X → ComplexGL Q) (p : X × Y) :
    bleach (fun z : X × Y => g z.1) p = bleach g p.1 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [bleach,boxAvg_eq,← univ_product_univ,expect_product,Function.comp_apply]
  simp

lemma bleach_spectator' [Nonempty X] (g : Y → ComplexGL Q) (p : X × Y) :
    bleach (fun z : X × Y => g z.2) p = bleach g p.2 :=
  (bleach_comp (Equiv.prodComm ..) (fun z => g z.1) p).trans (bleach_spectator ..)

lemma bleach_wire (e : Q ≃ R) (g : X → ComplexGL Q) (x : X) (a b : Q) :
    bleach (fun z => wire e (g z)) x (e a) (e b) = bleach g x a b := by
  simp [bleach,boxAvg,drone_wire]

lemma bleach_kron [Nonempty Q] [Nonempty R] (g : X → ComplexGL Q) (h : X → ComplexGL R) (x : X) :
    bleach (fun z => (g z).kronecker (h z)) x = bleach g x ⊗ₖ bleach h x := by
  let := Fintype.ofFinite X
  ext i j
  simp [bleach,boxAvg_eq,drone_kron,expect_add_distrib,kron_apply,
    Complex.exp_add]
  ring

end ComplexGL

/-! ## Site-controlled gate matrices -/

namespace Pattern

open Presentation Circuit ComplexGL Alphabet MatrixApprox Matrix
open scoped Kronecker

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

def screenFlip (X Q : Type) [Alphabet X] [Alphabet Q] (i : ι) :
    P.screenReg X Q i ≃ (P.Sites i → Q) × P.block X i :=
  Equiv.prodComm ..

def gateMatrix (g : X → ComplexGL Q) (i : ι) :
    Matrix (P.screenReg X Q i) (P.screenReg X Q i) ℂ :=
  (blockDiagonal fun x : P.block X i =>
    piKronecker fun j => bleach g (x j)).submatrix (P.screenFlip ..) (P.screenFlip ..)

lemma gateMatrix_apply (g : X → ComplexGL Q) (i : ι) (p q : P.screenReg X Q i) :
    P.gateMatrix g i p q =
      if p.1 = q.1 then ∏ j, bleach g (p.1 j) (p.2 j) (q.2 j) else 0 := by
  rw [gateMatrix, submatrix_apply, blockDiagonal_apply]
  rfl

lemma gateMatrix_one (i : ι) :
    P.gateMatrix (1 : X → ComplexGL Q) i = 1 := by
  simp only [gateMatrix, bleach_one, piKronecker_one]
  have h : (fun _ : P.block X i => (1 : Matrix (P.Sites i → Q) (P.Sites i → Q) ℂ)) = 1 := rfl
  rw [h, blockDiagonal_one, submatrix_one_equiv]

lemma gateMatrix_mul (g h : X → ComplexGL Q) (i : ι) :
    P.gateMatrix (g*h) i = P.gateMatrix g i * P.gateMatrix h i := by
  simp only [gateMatrix, bleach_mul, piKronecker_mul]
  rw [blockDiagonal_mul, submatrix_mul_equiv]

lemma gateMatrix_uni (g : X → ComplexGL Q) (h : ∀ x, Uni (g x)) (i : ι) :
    P.gateMatrix g i ∈ unitaryGroup _ ℂ := by
  have inv : (P.gateMatrix g i)ᴴ = P.gateMatrix g⁻¹ i := by
    ext p q
    rw [conjTranspose_apply, gateMatrix_apply, gateMatrix_apply]
    by_cases e : p.1 = q.1
    · rw [ite_eq_left e.symm, ite_eq_left e, e, star_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [bleach_uni g h, bleach_uni g⁻¹ (fun x => (h x).inv), Pi.inv_apply,
        uni_iff.mp (h _), conjTranspose_apply]
    · rw [ite_eq_right (Ne.symm e), ite_eq_right e, star_zero]
  constructor <;>
    rw [Matrix.star_eq_conjTranspose, inv, ← gateMatrix_mul] <;> simp [gateMatrix_one]

lemma gateMatrix_dial (d : X → Q → ℝ) :
    P.gateMatrix (fun x => wave (fun i => d x i)) =
      MatrixIso.expDiag w.temp (P.screenReg X Q).toFrame (P.gateScore d) := by
  funext i
  ext p q
  rw [gateMatrix_apply, MatrixIso.expDiag, diagonal_apply]
  by_cases hx : p.1 = q.1
  · rw [ite_eq_left hx]
    by_cases he : p=q
    · subst q
      rw [ite_eq_left rfl, gateScore, mul_div_cancel_left₀ _ (w.temp_pos i).ne']
      unfold MatrixAction.Replicas.sum
      rw [Real.exp_sum, Complex.ofReal_prod]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [bleach, wave_val, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, ← Complex.exp_add]
      simp [siteHeart,drone_wave, Function.comp_def]
      congr 1
      ring
    · rw [ite_eq_right he]
      obtain ⟨j,hj⟩ : ∃ j, p.2 j ≠ q.2 j := by
        by_contra! h
        exact he (Prod.ext hx (funext h))
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bleach,hj])
  · rw [ite_eq_right hx, ite_eq_right (show p ≠ q from fun h => hx (congrArg Prod.fst h))]

open scoped Matrix.Norms.L2Operator

def unitaryIso (A : ThermalReg w) (M : Mats A.toFrame A.toFrame) (h : ∀ i, M i ∈ unitaryGroup _ ℂ) :
    MatrixIso A A where
  mat := M
  back i := (M i)ᴴ
  ok := by
    have hh (i) : ‖M i‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (h i)).le
    have ht (i) := (w.temp_pos i).le
    exact .tight (fun i => (h i).2) (fun i => (h i).1)
      (.of_norm_le ht (.of_forall hh))
      (.of_norm_le ht (.of_forall fun i => (norm_star (M i)).le.trans (hh i)))

lemma exists_gateIso (te : w.temp = w.eps) (g : X → ComplexGL Q) :
    ∃ d : P.screenReg X Q ⇝ P.screenReg X Q, d.mat = P.gateMatrix g := by
  let u x := stageLeft (g x)
  let v x := stageRight (g x)
  let r x := pitch (g x)
  let A := P.screenReg X Q
  let U := unitaryIso A _ (P.gateMatrix_uni u (fun x => uni_stageLeft _))
  let V := unitaryIso A _ (P.gateMatrix_uni v (fun x => uni_stageRight _))
  let D := MatrixIso.dial A (P.gateScore_admissible te r)
  use V ⨟ (D ⨟ U)
  have he : g = u * (fun x => wave (fun i => r x i)) * v :=
    funext fun x => svd _
  conv_rhs => rw [he]
  funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, gateMatrix_mul, gateMatrix_mul, gateMatrix_dial]
  rfl

def gateIso (te : w.temp = w.eps) (g : X → ComplexGL Q) :
    P.screenReg X Q ⇝ P.screenReg X Q :=
  (exists_gateIso P te g).choose

variable (te : w.temp = w.eps)

lemma gateIso_mat (g : X → ComplexGL Q) :
    (P.gateIso te g).mat = P.gateMatrix g :=
  (exists_gateIso P te g).choose_spec

lemma gateIso_one :
    P.gateIso te (1 : X → ComplexGL Q) = idG := by
  apply MatrixIso.ext
  funext i
  rw [gateIso_mat, gateMatrix_one, MatrixIso.mat_idG]

lemma gateIso_mul (g h : X → ComplexGL Q) :
    P.gateIso te (g * h) = P.gateIso te h ⨟ P.gateIso te g := by
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, gateIso_mat, gateIso_mat, gateIso_mat, gateMatrix_mul]

lemma gateIso_dial (d : X → Q → ℝ) :
    P.gateIso te (fun x => wave (fun i => d x i)) =
      MatrixIso.dial (P.screenReg X Q) (P.gateScore_admissible te d) := by
  apply MatrixIso.ext
  rw [gateIso_mat, gateMatrix_dial, MatrixIso.mat_dial]

end Pattern

end OAI.NumberTheory.Transcendence.Schanuel
end

end

/-!
# Intertwining products of matrix actions

Pushing gates through the wiring identifications of classically- and
quantum-labelled registers gives the coherence identities for their
displacements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Pattern

open Presentation Circuit Alphabet ComplexGL

variable {ι : Type} {w : ThermalScale ι}

def Intertwines {X Y : ThermalReg w} (t : X ⇝ Y) (a : X ⇝ X) (b : Y ⇝ Y) : Prop :=
  t ⨟ b = a ⨟ t

namespace Intertwines

variable {X Y : ThermalReg w} {t : X ⇝ Y} {a : X ⇝ X} {b : Y ⇝ Y}

lemma of_perm {e : ∀ i, X i ≃ Y i} (ht : t = MatrixIso.perm e)
    (h : ∀ i p q, b.mat i (e i p) (e i q) = a.mat i p q) :
    Intertwines t a b := by
  subst t
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_perm, Equiv.mul_pmat, Equiv.pmat_mul]
  ext p q
  simpa using (h i ((e i).symm p) q)

variable {E : ThermalSystem w}

lemma act (h : Intertwines t a b) (x : E X) :
    run b (run t x) = run t (run a x) := by
  rw [← run_seq, h, run_seq]

lemma bill (h : Intertwines t a b) {x : E X} {y : E Y} (hy : y = run t x) :
    dist (run b y) y = dist (run a x) x := by
  rw [hy, h.act, dist_run]

end Intertwines

local macro "permutation_intertwiner" : tactic =>
  `(tactic|
    (apply Intertwines.of_perm
     · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
         MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
       rfl))

variable (P : Pattern w) (te : w.temp = w.eps) (E : ThermalSystem w)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

lemma gate_embed (f : X ≃ Y) (g : Y → ComplexGL Q) :
    Intertwines (P.embed f ⨷ idG) (P.gateIso te (g ∘ f)) (P.gateIso te g) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [bleach_comp]

lemma gate_wire (f : Q ≃ R) (g : X → ComplexGL Q) :
    Intertwines (idG ⨷ P.embed f) (P.gateIso te g)
      (P.gateIso te (fun x => wire f (g x))) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [bleach_wire]

lemma gate_outer (X : Type) [Alphabet X] (g : Y → ComplexGL Q) :
    Intertwines (invG assocG ⨟ P.zip X Y ⨷ idG)
      (idG ⨷ P.gateIso te g) (P.gateIso te (fun z => g z.2)) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, gateIso_mat, gateMatrix_apply]
  simp [bleach_spectator', Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma gate_inner (Y : Type) [Alphabet Y] (g : X → ComplexGL Q) :
    Intertwines (assocG ⨟ idG ⨷ swapG ⨟ invG assocG ⨟ P.zip X Y ⨷ idG)
      (P.gateIso te g ⨷ idG) (P.gateIso te (fun z => g z.1)) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, gateIso_mat, gateMatrix_apply]
  simp [bleach_spectator, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

omit [Fintype Q] in
lemma prod_ident (i : ι) (p q : P.block Q i) :
    ∏ j, (1 : Matrix Q Q ℂ) (p j) (q j) = (1 : Matrix (P.block Q i) _ ℂ) p q := by
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs with h he he <;> try rfl
  · exact (he (funext fun j => h j (Finset.mem_univ _))).elim
  · exact (h (fun _ _ => congrFun he _)).elim

lemma gate_post (R : Type) [Alphabet R] [Fintype R] [DecidableEq R] (g : X → ComplexGL Q) :
    Intertwines (assocG ⨟ idG ⨷ P.zip Q R)
      (P.gateIso te g ⨷ idG) (P.gateIso te (fun x => (g x).kronecker 1)) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, MatrixIso.mat_idG, gateMatrix_apply]
  simp [bleach_kron, Matrix.kroneckerMap_apply, show (fun _ : X => (1 : ComplexGL R)) = 1 from rfl,
    bleach_one, Finset.prod_mul_distrib, prod_ident]

lemma gate_pre (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q] (g : X → ComplexGL R) :
    Intertwines (assocG ⨟ idG ⨷ (swapG ⨟ P.zip Q R))
      (P.gateIso te g ⨷ idG)
      (P.gateIso te (fun x => (1 : ComplexGL Q).kronecker (g x))) := by
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, MatrixIso.mat_idG, gateMatrix_apply]
  rw [mul_comm]
  simp [bleach_kron, Matrix.kroneckerMap_apply, show (fun _ : X => (1 : ComplexGL Q)) = 1 from rfl,
    bleach_one, Finset.prod_mul_distrib, prod_ident]

lemma exists_replug {A B : ThermalReg w} (a : A ⇝ A) (e : ∀ i, B i ≃ A i) :
    ∃ b : B ⇝ B, ∀ i p q, b.mat i p q = a.mat i (e i p) (e i q) := by
  use MatrixIso.perm e ⨟ a ⨟ MatrixIso.perm (fun i => (e i).symm)
  intro i p q
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_perm, MatrixIso.mat_perm,
    Equiv.pmat_mul, Equiv.mul_pmat]
  simp

def unbox (Q : Type) [Alphabet Q] (i : ι) :
    P.block Q i ≃ P.screenReg Unit Q i where
  toFun q := ((fun _ => ()), q)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := rfl

def ReelIso (g : ComplexGL Q) (d : P.block Q ⇝ P.block Q) : Prop :=
  ∀ i p q, d.mat i p q = ∏ j, g.val (p j) (q j)

include te in
lemma reelIso_exists (g : ComplexGL Q) (h : g.val.det = 1) : ∃ d, P.ReelIso g d := by
  obtain ⟨d,hd⟩ := exists_replug (P.gateIso te (fun _ : Unit => g)) (P.unbox Q)
  use d
  intro i p q
  rw [hd, gateIso_mat, gateMatrix_apply, ite_eq_left (by rfl)]
  exact Finset.prod_congr rfl fun j _ => by
    rw [bleach_single _ (fun _ => h)]
    rfl

lemma gate_byKey (f : X → Equiv.Perm Q) :
    Intertwines (P.zip X Q) (P.gateIso te (fun x => perm (f x)))
      (P.embed (byKey f)) := by
  permutation_intertwiner
  intro i p q
  rw [embed, MatrixIso.mat_perm, Equiv.pmat_apply', gateIso_mat, gateMatrix_apply]
  have e : P.zipEquiv X Q i p = P.embedEquiv (byKey f) i (P.zipEquiv X Q i q) ↔
      p.1 = q.1 ∧ ∀ j, p.2 j = f (p.1 j) (q.2 j) := by
    constructor
    · intro h
      have h' : ∀ j, (p.1 j, p.2 j) = (q.1 j, f (q.1 j) (q.2 j)) := congrFun h
      simp only [Prod.mk.injEq] at h'
      exact ⟨funext (fun j => (h' j).1), fun j => (by rw [(h' j).1]; exact (h' j).2)⟩
    · rintro ⟨h₁,h₂⟩
      apply P.block_ext
      intro j
      simp [h₂ j,h₁]
  simp only [bleach_uni (fun x => perm (f x)) (fun x => Uni.perm _),
    perm_apply]
  simp only [Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs with h h₁ h₂ h₁ h₂ <;> try rfl
  · exact (h₂ (fun j _ => (e.mp h).2 j)).elim
  · exact (h₁ (e.mp h).1).elim
  · exact (h (e.mpr ⟨h₁, fun j => h₂ j (Finset.mem_univ _)⟩)).elim

lemma gate_stereo (X : Type) [Alphabet X] (g : ComplexGL (Q × R)) (h : g.val.det = 1) :
    ∃ d : P.block Q ◇ P.block R ⇝ P.block Q ◇ P.block R,
      (∀ i p q, d.mat i p q = ∏ j, g.val (p.1 j, p.2 j) (q.1 j, q.2 j)) ∧
      Intertwines (idG ⨷ P.zip Q R) (idG ⨷ d)
        (P.gateIso te (fun _ : X => g)) := by
  obtain ⟨a,ha⟩ := P.reelIso_exists te g h
  obtain ⟨d,hd⟩ := exists_replug (B := P.block Q ◇ P.block R) a (P.zipEquiv Q R)
  refine ⟨d, fun i p q => (hd i p q).trans (ha ..), ?_⟩
  permutation_intertwiner
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, hd, ha]
  simp [bleach_single (fun _ : X => g) (fun _ => h), Matrix.one_apply]

end Pattern

/-! ## ThermalSystem scale statements, before the ancient limit -/

/-- Packaged inputs. -/
structure MatrixAction.Construction where
  ι : Type
  w : Presentation.ThermalScale ι
  E : ThermalSystem w
  P : Pattern w
  C : ℝ
  B : Broadcast
  A : StateSpace
  te : w.temp = w.eps
  flame : E.TwoTempBound C
  ctrl : E.UnitCtrl
  dial : Presentation.MatrixIso.DiagonalLaw E
  gauge : Disk.Gauge E
  tr : Transmission E P B A

namespace MatrixAction.Construction

open Presentation Circuit ComplexGL Alphabet CAT Filter
open scoped Topology

variable (D : Construction)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

abbrev Rack (X Q : Type) [Alphabet X] [Alphabet Q] :=
  D.E (D.P.block X ◇ D.P.block Q)

def gate (g : X → ComplexGL Q) := D.P.gateIso D.te g

def amp := √(Real.log D.P.k)
lemma amp_pos : 0 < D.amp := Real.sqrt_pos_of_pos D.P.log_pos
lemma amp_sq : D.amp ^ 2 = Real.log D.P.k := Real.sq_sqrt D.P.log_pos.le

def imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) : D.Rack X Q :=
  x ⊠ D.P.ghz D.E Q t t

def invoice (x : D.E (D.P.block X)) (t : ℝ) (g : X → ComplexGL Q) : ℝ :=
  dist (run (D.gate g) (D.imageOf Q x t)) (D.imageOf Q x t) * D.amp

lemma invoice_embed (f : X ≃ Y) (x : D.E (D.P.block X)) (t : ℝ) (g : Y → ComplexGL Q) :
    D.invoice (run (D.P.embed f) x) t g = D.invoice x t (g ∘ f) := by
  apply congrArg (· * D.amp)
  exact (D.P.gate_embed D.te f g).bill (by rw [imageOf, imageOf, run_par, run_id])

lemma invoice_wire (f : Q ≃ R) (x : D.E (D.P.block X)) (t : ℝ) (g : X → ComplexGL Q) :
    D.invoice x t (fun p => wire f (g p)) = D.invoice x t g := by
  apply congrArg (· * D.amp)
  exact (D.P.gate_wire D.te f g).bill (by
    rw [imageOf, imageOf, run_par, run_id, D.P.run_embed_ghz _ _ le_rfl])

lemma invoice_spectator (x : D.E (D.P.block X)) (y : D.E (D.P.block Y)) (t : ℝ)
    (g : X → ComplexGL Q) :
    D.invoice (run (D.P.zip X Y) (x ⊠ y)) t (fun p => g p.1) = D.invoice x t g := by
  apply congrArg (· * D.amp)
  unfold gate
  rw [(D.P.gate_inner D.te Y g).bill (x := D.imageOf Q x t ⊠ y), run_par, run_id,
    dist_pack_right]
  unfold imageOf
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_seq, run_inv_assoc,
    run_par, run_id]

private lemma frame_comm {R : Type*} [GateSystem R] [Coherent R]
    {X Y Z Q : R} (p : X ◇ Y ⇝ Z) (b : X ⇝ X) (c : Y ◇ Q ⇝ Y ◇ Q)
    (a : Z ◇ Q ⇝ Z ◇ Q)
    (h : (invG assocG ⨟ p ⨷ idG) ⨟ a = (idG ⨷ c) ⨟ (invG assocG ⨟ p ⨷ idG)) :
    let t := (invG p ⨟ b ⨷ idG ⨟ p) ⨷ (idG : Q ⇝ Q)
    t ⨟ a = a ⨟ t := by
  intro t
  rw [← inv_seq_self_cancel (invG assocG ⨟ p ⨷ idG) a, h]
  unfold t
  circuit

lemma invoice_flick (b : D.P.block X ⇝ D.P.block X)
    (x : D.E (D.P.block (X × Y))) (t : ℝ) (g : Y → ComplexGL Q) :
    D.invoice (run (invG (D.P.zip X Y) ⨟ b ⨷ idG ⨟ D.P.zip X Y) x) t (fun p => g p.2) =
      D.invoice x t (fun p => g p.2) := by
  apply congrArg (· * D.amp)
  apply Pattern.Intertwines.bill (frame_comm _ b _ _ (D.P.gate_outer D.te X g))
  rw [imageOf, imageOf, run_par, run_id]

lemma wMap_snoc {R : Type*} [GateSystem R] {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)]
    [IsometricGates X] [∀ A, WSpace (X A)] [PreservesInterpolation X] {A B : R} (y : X B) :
    WMap (fun x : X A => x ⊠ y) where
  continuous := (isometry_pack_right _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ y) v h

section Caddy

variable (R : Type) [Alphabet R]

def caddy (x : D.Rack X Q) (t : ℝ) : D.Rack X (Q × R) :=
  run (assocG ⨟ idG ⨷ D.P.zip Q R) (x ⊠ D.P.ghz D.E R t t)

omit [Fintype Q] [DecidableEq Q] in
lemma isometry_caddy (t : ℝ) :
    Isometry (fun x : D.Rack X Q => D.caddy R x t) :=
  (isometry_run _).comp (isometry_pack_right _)

omit [Fintype Q] [DecidableEq Q] in
lemma dist_caddy_sq (x y : D.Rack X Q) (u t : ℝ) :
    (dist (D.caddy R x u) (D.caddy R y t) * D.amp) ^ 2 =
      (dist x y * D.amp) ^ 2 + 2 * (u-t)^2 * width R := by
  rw [caddy,caddy,dist_run,mul_pow,mul_pow,amp_sq,sq_pack,add_mul,
    D.P.dist_ghz_sq D.E R le_rfl le_rfl]
  ring

omit [Fintype Q] [DecidableEq Q] in
lemma wMap_caddy (t : ℝ) :
    WMap (fun x : D.Rack X Q => D.caddy R x t) :=
  (PreservesInterpolation.wMap_run _).comp (wMap_snoc _)

lemma caddy_imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) :
    D.caddy R (D.imageOf Q x t) t = D.imageOf (Q × R) x t := by
  rw [caddy,imageOf,imageOf,run_seq,run_assoc,run_par,run_id,D.P.ghz_prod _ _ _ le_rfl]

variable [Fintype R] [DecidableEq R]

lemma caddy_run (x : D.Rack X Q) (t : ℝ) (g : X → ComplexGL Q) :
    D.caddy R (run (D.gate g) x) t =
      run (D.gate (fun p => (g p).kronecker 1)) (D.caddy R x t) := by
  unfold gate caddy
  rw [(D.P.gate_post D.te R g).act, run_par, run_id]

end Caddy

lemma charge_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : D.E (D.P.block X)) (u t : ℝ) (g : X → ComplexGL R) :
    let b := D.caddy R (D.imageOf Q x u) t
    dist (run (D.gate (fun p => (1 : ComplexGL Q).kronecker (g p))) b) b * D.amp =
      D.invoice x t g := by
  dsimp only [invoice,gate,imageOf,caddy]
  rw [(D.P.gate_pre D.te Q g).bill (x := D.imageOf R x t ⊠ D.P.ghz D.E Q u u),
    run_par, run_id, dist_pack_right, imageOf]
  rw [imageOf, run_seq, run_assoc, run_par, run_seq, run_assoc, run_par, run_seq, run_swap]

lemma charge_flame
    (x : D.E (D.P.block X))
    {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
    {a : ℝ} (ha : 0 ≤ a)
    {p q : Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j) :
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    let g := additive h (Real.exp (-a * D.P.k))
    let b := D.caddy (Fin 2) (D.imageOf Quart x u) t
    dist (run (D.gate (fun _ => g)) b) b * D.amp ≤ D.C * Real.exp (-a / D.C) := by
  intro h g b
  have hg : g.val.det = 1 := Matrix.det_transvection_of_ne _ _ h _
  obtain ⟨d,hd,hg⟩ := D.P.gate_stereo D.te X g hg
  unfold b caddy imageOf gate
  rw [run_seq, run_assoc, hg.act, dist_run, run_par, run_id, dist_pack_left]
  exact D.flame.bound D.te D.P hu ht ha hp hi d hd

section Origin

lemma phaseInvariant (X Q : Type) [Alphabet X] [Alphabet Q] {s t : ℝ} (h : s ≤ t) :
    MatrixIso.PhaseInvariant (D.imageOf Q (D.P.ghz D.E X s t) t) := by
  intro f hf
  apply D.ctrl (D.P.warm_block X) (D.P.warm_block Q) (D.P.kmul h) le_rfl
  · intro i
    rw [MatrixIso.mat_phase]
    exact mul_eq_one_comm.mp (MatrixIso.phase_rot _ f hf i)
  · intro i p q h
    rw [MatrixIso.mat_phase]
    exact Matrix.diagonal_apply_ne _ (fun e => h (congrArg Prod.fst e))

lemma gate_uni {s t : ℝ} (h : s ≤ t) {g : X → ComplexGL Q} (hg : ∀ p, Uni (g p)) :
    run (D.gate g) (D.imageOf Q (D.P.ghz D.E X s t) t) =
      D.imageOf Q (D.P.ghz D.E X s t) t := by
  apply D.ctrl (D.P.warm_block X) (D.P.warm_block Q) (D.P.kmul h) le_rfl
  · intro i
    rw [gate,D.P.gateIso_mat]
    exact (D.P.gateMatrix_uni g hg i).1
  · intro i p q h
    rw [gate,D.P.gateIso_mat,D.P.gateMatrix_apply,ite_eq_right h]

lemma run_gate_mul (g h : X → ComplexGL Q) (x : D.Rack X Q) :
    run (D.gate (g*h)) x = run (D.gate g) (run (D.gate h) x) := by
  rw [gate,D.P.gateIso_mul,run_seq,gate,gate]

lemma invoice_wave [Fintype X] {s t : ℝ} (h : s ≤ t) (d : X → Q → ℂ) :
    D.invoice (D.P.ghz D.E X s t) t (fun p => wave (d p)) ^ 2 =
      driftSq D.P.k (fun p q => (d p q).re) := by
  let f p q := (d p q).re
  let u p := wave (fun q => d p q - f p q)
  have hu (p) : Uni (u p) := Uni.wave (by intro q; simp [f])
  have e : (fun p => wave (d p)) = (fun p => wave (fun q => f p q)) * u := by
    funext p
    rw [Pi.mul_apply]
    unfold u
    rw [← wave_add]
    congr 1
    funext q
    simp
  rw [e,invoice,run_gate_mul,D.gate_uni h hu,gate,D.P.gateIso_dial,mul_pow,amp_sq,dist_comm]
  rw [← D.P.drift_eq f]
  congr 1
  exact tendsto_nhds_unique
    (D.dial (D.phaseInvariant X Q h) _ (D.P.gateScore_fourth_bdd D.te f))
    (D.P.gateScore_second D.te f)

lemma invoice_bound (g : X → ComplexGL Q) :
    ∃ C, ∀ {s t : ℝ}, s ≤ t → D.invoice (D.P.ghz D.E X s t) t g ≤ C := by
  let := Fintype.ofFinite X
  let u p := stageLeft (g p)
  let v p := stageRight (g p)
  let f p q := (pitch (g p) q : ℂ)
  let a p := wave (f p)
  refine ⟨√(driftSq D.P.k (fun p q => (f p q).re)), ?_⟩
  intro s t h
  apply Real.le_sqrt_of_sq_le
  apply le_of_eq
  rw [← D.invoice_wave h f]
  congr 1
  have hu (p) : Uni (u p) := uni_stageLeft _
  have hv (p) : Uni (v p) := uni_stageRight _
  conv_lhs => rw [show g = u * a * v from funext fun p => svd _]
  rw [invoice,run_gate_mul,D.gate_uni h hv,run_gate_mul]
  conv_rhs =>
    rw [invoice, ← dist_run (D.gate u)]
    rw [D.gate_uni h hu]

end Origin

end MatrixAction.Construction
end OAI.NumberTheory.Transcendence.Schanuel
