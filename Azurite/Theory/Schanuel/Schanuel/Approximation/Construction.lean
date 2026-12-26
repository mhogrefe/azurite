/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Approximation/Construction.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Places.Packet
public import Azurite.Theory.Schanuel.Schanuel.ArithmeticPlane.Approximation
import Azurite.Theory.Schanuel.Schanuel.Approximation.Packets
import Azurite.Theory.Schanuel.Schanuel.Approximation.Coherence
import Azurite.Theory.Schanuel.Schanuel.Ax.Tangents
import Azurite.Theory.Schanuel.Shared.FieldDerivation

set_option linter.all false -- as in the upstream build

/-! # Construction of arithmetic approximation data

Starting with a counterexample from the Ax step, use a sequence of
packets to construct coherent approximations. Verify the
transversality condition using derivations in an ultraproduct.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open ArithmeticPlane Places Orbit PolynomialGap

namespace Approximation

open MovingFlags Filter

variable {ι : Type} {K : IntermediateField ℚ ℂ}
variable {good : Law → Prop} {y z : Option ι → K} {i₀ : Option ι}

private def dlog (D : Derivation ℚ ℂ ℂ) : ℂ →+ ℂ where
  toFun x := D (Complex.exp x) / Complex.exp x
  map_zero' := by simp
  map_add' x y := by
    rw [Complex.exp_add, D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

private lemma on_plane {J : Finset ι} {η c : ℝ}
    (P : ScalePacket good y z i₀ J η c) (D : Derivation ℚ ℂ ℂ) (i) :
    let r := disc (P.sample ∘ y) (P.sample ∘ z) D
    r i = ∑ j, r (col J j) * ((P.W i j : ℂ)/P.p) := by
  have rel := congrArg D (P.rel i)
  have log := congrArg (dlog D) (P.linear P.center i)
  simp only [← nsmul_eq_mul, ← zsmul_eq_mul, map_sum, map_nsmul, map_zsmul] at rel log
  have h k : dlog D (P.L 1 k) = D (P.sample (y k)) / P.sample (y k) := by
    change D (Complex.exp _) / _ = _
    rw [P.exp P.center]; rfl
  simp only [h, nsmul_eq_mul, zsmul_eq_mul] at rel log
  simp only [disc_apply, Function.comp_apply, ← mul_div_assoc, ← Finset.sum_div]

  have hp : (P.p : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  rw [eq_div_iff hp, mul_comm _ (P.p : ℂ), mul_sub, rel, log, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by rw [← mul_sub, mul_comm])

private abbrev U := hyperfilter ℕ

local instance : Module ℚ (UltraGerm U ℂ) := Algebra.toModule

private def tang (D : Derivation ℚ ℂ ℂ) : Derivation ℚ (UltraGerm U ℂ) (UltraGerm U ℂ) :=
  let f : UltraGerm U ℂ →+ UltraGerm U ℂ := {
    toFun := Germ.map D
    map_zero' := Germ.coe_eq.mpr (.of_forall (fun _ => map_zero D))
    map_add' x y := by
      induction x using Germ.inductionOn; induction y using Germ.inductionOn
      exact Germ.coe_eq.mpr (.of_forall (fun _ => map_add ..))
  }
  Derivation.mk' { f with map_smul' := map_rat_smul f } (by
    intro x y
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    rw [smul_eq_mul, smul_eq_mul]
    exact Germ.coe_eq.mpr (.of_forall (fun _ => D.leibniz ..)))

namespace PacketSequence

variable (C : PacketSequence good y z i₀)

private def samples (a : K) (n : ℕ) := (C.day n).sample a
private def dir (i) (j : Pivots C.J) (n) :=
  ((C.day n).W i j : ℂ) / (C.day n).p

private lemma span_all [Fintype ι]
    (adv : Counterexample y z K.val.toRingHom) (ht : Transcendental ℚ (y i₀ : ℂ))
    (f : K →+* UltraGerm U ℂ)
    (hf : ∀ a ∈ Set.range y ∪ Set.range z, f a = seqGerm U (C.samples a)) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
      Submodule.span (UltraGerm U ℂ) (Set.range fun j i => seqGerm U (C.dir i j)) = ⊤ := by
  obtain ⟨D, hD⟩ : ∃ D : Derivation ℚ ℂ ℂ, D (y i₀) ≠ 0 :=
    not_forall.mp fun h => ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr h)
  apply adv.ax f (tang D)
  · exact fun j i => Germ.coe_eq.mpr (.of_forall fun n => by simp [dir, Derivation.leibniz_div])
  · let r i n := disc ((C.day n).sample ∘ y) ((C.day n).sample ∘ z) D i
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨fun j => seqGerm U (r (col C.J j)), funext fun i => ?_⟩
    rw [Finset.sum_apply, disc_apply, Function.comp_apply, Function.comp_apply,
      hf _ (.inl ⟨i,rfl⟩), hf _ (.inr ⟨i,rfl⟩)]
    exact (map_sum (Germ.coeRingHom U.toFilter) (fun j => r (col C.J j) * C.dir i j) _).symm.trans
      (Germ.coe_eq.mpr (.of_forall fun n => (Finset.sum_apply ..).trans (on_plane _ D i).symm))
  · refine ⟨i₀, fun h => ?_⟩
    obtain ⟨n, hn⟩ := (Germ.coe_eq.mp (hf _ (.inl ⟨_, rfl⟩) ▸ h)).exists
    exact hD (by rwa [← (C.day n).fixed i₀ (.inl rfl)])

/-- When every `y i` is algebraic, the pivots are all indices and the plane is everything. -/
private lemma cols_top [Fintype ι] (adv : Counterexample y z K.val.toRingHom)
    (halg : ∀ i, IsAlgebraic ℚ (y i : ℂ)) :
    Submodule.span (UltraGerm U ℂ) (Set.range fun j i => seqGerm U (C.dir i j)) = ⊤ := by
  classical
  let P := C.day 0
  have hp : (P.p : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  -- At the center, the logarithms are the `z i`.
  have hL (i) : P.L 1 i = z i := by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (((P.exp P.center i).trans (P.fixed i (.inr (halg i)))).trans (adv.exp i).symm)
    have hm' : P.L 1 i = (z i : ℂ) + m * (2 * Real.pi * Complex.I) := hm
    have hd := P.L_close P.center i
    rw [hm', dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_intCast] at hd
    have h2π : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      simp [Real.pi_pos.le]
    rw [h2π] at hd
    have h1 : Real.exp (-((P.k : ℝ) ^ (1 + C.η))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have : m = 0 := by
      by_contra hm0
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      nlinarith [Real.two_le_pi]
    rw [hm', this, Int.cast_zero, zero_mul, add_zero]
  -- Every index is a pivot.
  have hli : LinearIndependent ℚ (fun i => (z i : ℂ)) :=
    adv.li.map' (K.val.toLinearMap) (LinearMap.ker_eq_bot.mpr K.val.injective)
  have surj (i) : i ∈ Set.range (col C.J) := by
    by_contra hi
    apply hli.notMem_span_image hi
    have rel := P.linear P.center i
    simp only [hL] at rel
    have : (z i : ℂ) = ∑ j, ((P.W i j : ℚ) / P.p) • (z (col C.J j) : ℂ) := by
      simp only [Rat.smul_def]
      push_cast
      rw [eq_comm, ← mul_right_inj' hp, Finset.mul_sum, rel]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  -- The columns are the standard basis.
  have col_eq (j) : (fun i => seqGerm U (C.dir i j)) = Pi.single (col C.J j) 1 := by
    funext i
    obtain ⟨j', rfl⟩ := surj i
    have inj : Function.Injective (col C.J) := Option.map_injective Subtype.val_injective
    rw [Pi.single_apply]
    by_cases h : j' = j
    · subst h
      rw [if_pos rfl]
      exact Germ.coe_eq.mpr (.of_forall fun n => by
        simp [dir, (C.day n).pivot, (show ((C.day n).p : ℂ) ≠ 0 by exact_mod_cast (C.day n).pos.ne')])
    · rw [if_neg (inj.ne h)]
      exact Germ.coe_eq.mpr (.of_forall fun n => by simp [dir, (C.day n).offdiag h])
  refine eq_top_iff.mpr
    ((Pi.basisFun (UltraGerm U ℂ) (Option ι)).span_eq ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ := surj i
  exact Submodule.subset_span ⟨j, (col_eq j).trans (Pi.basisFun_apply _ _ _).symm⟩

private lemma k_grows : Tendsto (fun n => (C.day n).k) U atTop :=
  (tendsto_atTop_mono C.grows tendsto_id).mono_left Nat.hyperfilter_le_atTop

private def bundle : Bundle U where
  k := ⟨fun n => (C.day n).k, tendsto_natCast_atTop_atTop.comp C.k_grows⟩
  η := C.η
  pos := C.margin.1
  small := C.margin.2
  μ n := (C.day n).μ
  S n := {σ | ∃ u, σ ∈ (C.day n).event u}
  center n := ⟨0,(C.day n).center⟩
  mass n := ((C.day n).mass 0).trans ((C.day n).μ.mass_mono (fun _ h => ⟨0,h⟩))

private lemma save (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in U, ((C.day n).k : ℝ) ^ C.c n ≤ C.bundle.k.height n ^ r := by
  have := C.cheap.mono_left Nat.hyperfilter_le_atTop
  filter_upwards [this.eventually (ge_mem_nhds hr)] with n hn
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans (C.day n).large) hn

private lemma shadow (a : K) (ha : a ∈ Set.range y ∪ Set.range z) :
    C.bundle.Shadow (seqGerm U (C.samples a)) a :=
  C.bundle.shadow_of_close _ _
    ((C.bundle.light_fleck _).mpr (fun r hr => (C.save r hr).mono fun n hn =>
      ((C.day n).height a ha).trans hn))
    (1+2*C.bundle.η) (by linarith [C.bundle.pos])
    (.of_forall fun n _ ⟨_,h⟩ => (C.day n).close h a ha)

private theorem finish [Fintype ι] (adv : Counterexample y z K.val.toRingHom)
    (ht : Transcendental ℚ (y i₀ : ℂ) ∨ ∀ i, IsAlgebraic ℚ (y i : ℂ)) :
    ∃ P : ApproxData (Pivots C.J) y z U, ∀ n, good (P.μ n) := by
  -- Embed K coherently
  obtain ⟨f, hf⟩ := C.bundle.extend K _ adv.generated (fun a ha => ⟨_, C.shadow a ha⟩)
  have lift_eq (a) (ha : a ∈ Set.range y ∪ Set.range z) :
      (f a : UltraGerm U ℂ) = seqGerm U (C.samples a) :=
    (hf a).unique (C.shadow a ha)
  have rep (a : K) : ∃ v, (f a : UltraGerm U ℂ) = seqGerm U v ∧
      (a ∈ Set.range y ∪ Set.range z → v = C.samples a) := by
    by_cases ha : a ∈ Set.range y ∪ Set.range z
    · exact ⟨_, lift_eq a ha, fun _ => rfl⟩
    · exact ⟨_, (Quotient.out_eq _).symm, fun h => (ha h).elim⟩
  choose eval lift eval_eq using rep
  have sh (a) : C.bundle.Shadow (seqGerm U (eval a)) a := by rw [← lift]; exact hf a

  -- The plane in the coherent field
  have ps (r : ℝ) (hr : 0 < r) := (C.save r hr).mono fun n hn => (C.day n).p_size.trans hn
  have ws (r : ℝ) (hr : 0 < r) := (C.save r hr).mono fun n hn i j =>
    ((C.day n).W_size i j).trans hn
  have pm : seqGerm U (fun n => ((C.day n).p : ℂ)) ∈ C.bundle.field := by
    simpa using C.bundle.integer_mem (fun n => (C.day n).p) (by simpa using ps)
  have qm (i j) : seqGerm U (C.dir i j) ∈ C.bundle.field :=
    div_mem (C.bundle.integer_mem _ (fun r hr => (ws r hr).mono fun _ h => h i j)) pm

  -- Assemble
  exact ⟨{
    adv := adv
    k := fun n => (C.day n).k
    k_large := fun n => (C.day n).large
    k_grows := C.k_grows
    η := C.η
    margin := C.margin
    d := fun n => (C.day n).d
    depth := fun n => (C.day n).depth
    p := fun n => (C.day n).p
    pos := fun n => (C.day n).pos
    W := fun n => (C.day n).W
    pivot := col C.J
    diag := fun n => (C.day n).pivot
    offdiag := fun n => (C.day n).offdiag
    p_small := ps
    W_small := ws
    μ := fun n => (C.day n).μ
    packet := fun n => (C.day n).event
    mass := fun n u => le_trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast one_le_two.trans (C.day n).large)
      (show C.η-1 ≤ 2*C.η-1 by linarith [C.margin.1])) ((C.day n).mass u)
    center := fun n => (C.day n).center
    fixes := fun {n} => (C.day n).fixes
    eval := eval
    height := fun a =>
      (C.bundle.light_fleck _).mp ((C.bundle.mem_field _).mp (sh a).1).light
    close := fun a => (sh a).close.mono fun _ h _ σ hs => h σ ⟨_,hs⟩
    L := fun n => (C.day n).L
    period := fun {n} => (C.day n).period
    exp := fun {n _ _} h i => by rw [eval_eq _ (.inl ⟨i,rfl⟩)]; exact (C.day n).exp h i
    L_close := fun {n} => (C.day n).L_close
    linear := fun {n} => (C.day n).linear
    shoot := fun {n} => (C.day n).shoot
    M := C.bundle.field
    lift := f
    lift_eq := lift
    Q := Matrix.of (fun i j => ⟨_, qm i j⟩)
    Q_eq := fun _ _ => rfl
    p_mem := pm
    tame := fun a ha => by
      have h := ((C.bundle.mem_field _).mp ha).tame
      simpa only [one_mul] using! (C.bundle.cap.sub_seqGerm a).mp h 1 one_pos
    transverse := (Ax.disc_cover_map_iff _ _ _ C.bundle.field.subtype).mp (by
      rcases ht with ht | halg
      · exact C.span_all adv ht (C.bundle.field.subtype.comp f) lift_eq
      · exact eq_top_iff.mpr (le_sup_of_le_right (C.cols_top adv halg).ge))
  }, fun n => (C.day n).approved⟩

end PacketSequence
end Approximation

public theorem NoCounterexample.of_estimates :
    Sheets → SheetOrbits → PacketBound → NoApproxData → NoCounterexample := by
  rintro sheets stations service ⟨good, hg, no⟩ ι _ K y z adv
  obtain ⟨i₀, ht⟩ : ∃ i₀, Transcendental ℚ (y i₀ : ℂ) ∨ ∀ i, IsAlgebraic ℚ (y i : ℂ) := by
    by_cases h : ∀ i, IsAlgebraic ℚ (y i : ℂ)
    · exact ⟨none, .inr h⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact ⟨i, .inl hi⟩
  obtain ⟨C⟩ := Approximation.calendar hg adv i₀
  obtain ⟨P, hP⟩ := C.finish adv ht
  exact no ι _ K y z _ P hP

end OAI.NumberTheory.Transcendence.Schanuel
