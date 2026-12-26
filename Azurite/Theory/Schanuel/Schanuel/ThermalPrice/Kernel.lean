/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Kernel.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Words
public import Mathlib.LinearAlgebra.Pi
public import Azurite.Theory.Schanuel.Tensor.Flat.Upgrade
public import Azurite.Theory.Schanuel.PeriodRelations.TensorCost.GaussianWidth

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-!
# Local prices at archimedean embeddings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

variable [Nonempty X] [Nonempty Y]

section

variable [Fintype X] [Fintype Y]

lemma safe (L : Layout Plane X) (N : Layout Plane Y)
    {M : Matrix X Y K} {b} (h : Op (M.map σ) b) (y) :
    P.ρ L (M *ᵥ y) ≤ cold v (L.prod N) (vec M) * b ^ t * P.ρ N y :=
  P.pay (.sure M le_rfl h rfl)

lemma pure {M : Matrix X Y K} {b} (hp : (LX.prod LY).Pure (vec M))
    (h : Op (M.map σ) b) (y) :
    P.ρ LX (M *ᵥ y) ≤ b ^ t * P.ρ LY y :=
  P.pay (.free M hp h rfl)

lemma pure_one {M : Matrix X Y K} (hp : (LX.prod LY).Pure (vec M))
    (h : Op (M.map σ) 1) (y) : P.ρ LX (M *ᵥ y) ≤ P.ρ LY y := by simpa using P.pure hp h y

end

variable [Finite X] [Finite Y]

lemma pull {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← policy_apply]
  exact P.pure_one (policy_pure hl) (by rw [policy_map]; exact Op.policy hf) y

lemma embed {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f)
    (y : Y → K) (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    P.ρ LX (y ∘ f) = P.ρ LY y := by
  refine le_antisymm (P.pull hl hf _) ?_
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  conv_lhs => rw [← policy_transpose_apply hf y hy]
  exact P.pure_one (policy_transpose_pure hl)
    (by rw [Matrix.transpose_map,policy_map]; exact (Op.policy hf).transpose) _

lemma mask {f : X → K} (hf : LX.Pure f) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ‖σ (f i)‖ ≤ b) (x) :
    P.ρ LX (fun i => f i * x i) ≤ b ^ t * P.ρ LX x := by
  let := Fintype.ofFinite X
  rw [show (fun i => f i * x i) = Matrix.diagonal f *ᵥ x by
    funext i; simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]]
  refine P.pure ?_ ?_ _
  · refine ((hf.pull (LX.local_fst LX)).mul (policy_pure (K := K) LX.local_id)).congr ?_
    intro i
    simp [vec,Matrix.diagonal_apply,policy]
  · rw [show (Matrix.diagonal f).map σ = Matrix.diagonal (σ ∘ f) by
      ext; simp [Matrix.diagonal_apply,apply_ite σ]]
    exact Op.diagonal _ hb h

lemma smul_le (L : Layout Plane X) (a : K) (x) :
    P.ρ L (a • x) ≤ ‖σ a‖ ^ t * P.ρ L x :=
  P.mask (L.pure_const a) (norm_nonneg _) (fun _ => le_rfl) x

lemma smul (L : Layout Plane X) (a : K) (x) :
    P.ρ L (a • x) = ‖σ a‖ ^ t * P.ρ L x := by
  by_cases ha : a = 0
  · simp [ha,Real.zero_rpow P.tpos.ne']
  have h := P.smul_le L a⁻¹ (a • x)
  rw [inv_smul_smul₀ ha,map_inv₀,norm_inv,Real.inv_rpow (norm_nonneg _)] at h
  have : 0 < ‖σ a‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha)
  exact le_antisymm (P.smul_le ..) ((le_inv_mul_iff₀ (by positivity)).mp h)

lemma lower (L : Layout Plane X) (x) (i : X) : ‖σ (x i)‖ ^ t ≤ P.ρ L x := by
  have h := P.pull (ground.local_const L i) (fun _ _ _ => Subsingleton.elim ..) x
  rwa [show x ∘ (fun _ : Unit => i) = x i • 1 from funext fun _ => (mul_one _).symm,
    smul, P.unit, mul_one] at h

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Sparse support relabeling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

lemma extend_local [Nonempty Y] {p : I → X} {q : I → Y}
    (h : ∀ i j a, LX.rel a (p i) (p j) → LY.rel a (q i) (q j)) :
    ∃ f, LX.Local LY f ∧ ∀ i, f (p i) = q i := by
  have ft (a) : Function.FactorsThrough (LY.coord a ∘ q) (LX.coord a ∘ p) :=
    fun i j e => LY.at_coord _ _ _ (h i j a ((LX.coord_eq_iff ..).mp e))
  choose g hg using fun a => (Function.factorsThrough_iff _).mp (ft a)
  let f x := LY.legEquiv.symm fun a => g a (LX.coord a x)
  have e x a : LY.coord a (f x) = g a (LX.coord a x) :=
    congrFun (LY.legEquiv.apply_symm_apply _) a
  refine ⟨f, fun a x y hr => ?_, fun i => LY.separate fun a => ?_⟩
  · rw [← LY.coord_eq_iff,e,e, LX.at_coord _ _ _ hr]
  · rw [← LY.coord_eq_iff,e]
    exact congrFun (hg a).symm i

lemma sparse [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {x : X → K} {y : Y → K}
    (p : I → X) (q : I → Y)
    (hl : ∀ i j a, LX.rel a (p i) (p j) ↔ LY.rel a (q i) (q j))
    (he : ∀ i, x (p i) = y (q i))
    (hx : ∀ j, x j ≠ 0 → j ∈ Set.range p)
    (hy : ∀ j, y j ≠ 0 → j ∈ Set.range q) :
    P.ρ LX x = P.ρ LY y := by
  obtain ⟨f,lf,ef⟩ := extend_local (fun i j a => (hl i j a).mp)
  obtain ⟨g,lg,eg⟩ := extend_local (fun i j a => (hl i j a).mpr)
  let z (j : X × Y) := if ∃ i, (p i, q i) = j then x j.1 else 0
  have ex : x = z ∘ (fun j => (j,f j)) := funext fun j => (ite_eq_left_iff.2 fun c =>
    by_contra fun h => c ((hx j (Ne.symm h)).elim fun i e => ⟨i, by simp [← e, ef]⟩)).symm
  have ey : y = z ∘ (fun j => (g j,j)) := funext fun j => by
    dsimp [z]
    split_ifs with c
    · obtain ⟨i,h⟩ := c
      obtain rfl : q i = j := congrArg Prod.snd h
      rw [eg,he]
    · exact by_contra fun h => c ((hy j h).elim fun i e => ⟨i, by rw [← e, eg]⟩)
  rw [ex, ey]
  trans P.ρ (LX.prod LY) z
  · exact P.embed (LX.local_id.prod lf) (fun _ _ e => congrArg Prod.fst e) z
      fun j n => ite_eq_right fun ⟨i, e⟩ => n ⟨p i, e ▸ Prod.ext rfl (ef _)⟩
  · exact (P.embed (lg.prod LY.local_id) (fun _ _ e => congrArg Prod.snd e) z
      fun j n => ite_eq_right fun ⟨i, e⟩ => n ⟨q i, e ▸ Prod.ext (eg _) rfl⟩).symm

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Exact labeling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma label_ne (J X : Type) [Nonempty X] : shared J X K ≠ 0 :=
  fun h => by simpa [shared] using congrFun h (fun _ => Classical.arbitrary X)

lemma label_embedding (σ : K →+* ℂ) (J X : Type) :
    σ ∘ shared J X K = shared J X ℂ := by
  ext; simp [shared, apply_ite σ]

lemma label_cold (K : Subfield ℂ) (hv : v.Tight) (s : Finset Plane)
    (X : Type) [Fintype X] [Nonempty X] :
    cold v (OAI.NumberTheory.Transcendence.Tensor.broadcast s X) (shared s X K) = (Fintype.card X : ℝ) ^ width s := by
  rw [cold,label_embedding,v.sh_eq_exp,hv.overhead,mul_comm (width s),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_bits]

lemma label_length (J X : Type) [Fintype X] [Nonempty J] [Fintype (J → X)] :
    eu (shared J X ℂ) ^ 2 = Fintype.card X := by
  rw [eu_sq]
  have e (f) : ‖shared J X ℂ f‖ ^ 2 = shared J X ℝ f * 1 := by
    unfold shared; split <;> simp
  simp only [e]
  rw [Layout.sum_shared_mul]
  simp

namespace LocalPrice

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

def label (s : Finset Plane) (X : Type) [Finite X] :=
  P.ρ (OAI.NumberTheory.Transcendence.Tensor.broadcast s X) (shared s X K)

lemma label_pos (s : Finset Plane) (X : Type) [Finite X] [Nonempty X] :
    0 < P.label s X :=
  P.pos _ (label_ne _ _)

def Sharp : Prop :=
  ∀ s : Finset Plane, s.Nonempty → P.label s (ZMod 2) = (2 : ℝ) ^ (width s + t/2)

lemma label_le (hv : v.Tight) (hs : s.Nonempty) (X : Type) [Fintype X] [Nonempty X] :
    P.label s X ≤ (Fintype.card X : ℝ) ^ (width s + t/2) := by
  let : Nonempty (↥s) := hs.to_subtype
  refine (P.upper (OAI.NumberTheory.Transcendence.Tensor.broadcast s X) _).trans ?_
  rw [cost,label_cold K hv,obs,label_embedding, Real.rpow_add (by positivity),
    ← label_length s X, ← Real.rpow_natCast_mul (eu_nonneg _),
    ← Real.rpow_natCast_mul (eu_nonneg _)]
  apply le_of_eq
  push_cast; rw [show 2 * (t/2) = t by ring]

lemma label_mono (s : Finset Plane)
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : Fintype.card X ≤ Fintype.card Y) :
    P.label s X ≤ P.label s Y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let g : (s → X) → (s → Y) := fun p => f ∘ p
  have hl : (OAI.NumberTheory.Transcendence.Tensor.broadcast s X).Local (OAI.NumberTheory.Transcendence.Tensor.broadcast s Y) g :=
    fun _ _ _ h i hi => congrArg f (h i hi)
  have hg : Function.Injective g := fun _ _ h => funext fun i => f.injective (congrFun h i)
  have e : shared s Y K ∘ g = shared s X K := by
    funext p
    simp [shared,g]
  unfold label
  rw [← e]
  exact P.pull hl hg _

lemma label_pow (s : Finset Plane) (X : Type) [Finite X] (n : ℕ) :
    P.label s X ^ n = P.label s (Fin n → X) := by
  unfold label ρ
  rw [← map_pow]
  exact congrArg _ (Raw.label_pow K (X := X) (fun i : s => (i : Plane)) n)

lemma label_eq (hv : v.Tight) (hs : s.Nonempty) (hp : P.Sharp)
    (X : Type) [Fintype X] [Nonempty X] :
    P.label s X = (Fintype.card X : ℝ) ^ (width s + t/2) := by
  let u := width s + t/2
  have hu : 0 ≤ u := add_nonneg (PeriodRelations.TensorCost.width_nonneg _) (by have := P.tpos; positivity)
  refine le_antisymm (P.label_le hv hs X) ?_
  by_contra! hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((2:ℝ) ^ u)
    ((one_lt_div (P.label_pos s X)).mpr hn)
  change _ < ((_ ^ u) / _) ^ n at hn
  rw [div_pow, lt_div_iff₀ (pow_pos (P.label_pos s X) n),
    Profile.pow_rpow_comm (by positivity)] at hn
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (x := Fintype.card X ^ n)
    (by exact Nat.succ_le_of_lt (by positivity)) (show 1 < 2 by decide)
  have pm := P.label_mono s (X := Fin m → ZMod 2) (Y := Fin n → X)
    (by simpa [ZMod.card])
  rw [← label_pow, ← label_pow, hp s hs, Profile.pow_rpow_comm (by positivity)] at pm
  rw [pow_succ'] at hi
  refine hn.not_ge ((Real.rpow_le_rpow (by positivity)
    (show (Fintype.card X : ℝ)^n ≤ 2 * 2^m by exact_mod_cast hi.le) hu).trans ?_)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left pm (by positivity)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Direct sums in a sharp token
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

def Apart (s : Finset Plane) (L : Layout Plane X) (x : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j k l, L.rel a k l → x i k ≠ 0 → x j l ≠ 0 → i = j

variable {x : I → X → K}

lemma Apart.sub (hx : Apart s LX x) (p : I → Prop) : Apart s LX (fun i : Subtype p => x i) :=
  fun a ha _ _ _ _ r h g => Subtype.ext (hx a ha _ _ _ _ r h g)

lemma Apart.word (hx : Apart s LX x) (n : ℕ) :
    Apart s (LX.pow n) (LocalPrice.word x) := by
  intro a ha f g k l r hk hl
  rw [LocalPrice.word,tpi_apply,Ne,Finset.prod_eq_zero_iff] at hk hl
  exact funext fun j => hx a ha _ _ _ _ (r j)
    (fun h => hk ⟨j,Finset.mem_univ _,h⟩) (fun h => hl ⟨j,Finset.mem_univ _,h⟩)

variable [Fintype I]

variable [Finite X] [Nonempty X]

lemma project (hs : s.Nonempty) (hx : Apart s LX x) (p : I → Prop) [DecidablePred p] :
    P.ρ LX (∑ i : Subtype p, x i) ≤ P.ρ LX (∑ i, x i) := by
  obtain ⟨a,ha⟩ := hs
  let m k := LX.coord a k
  let hit d := ∃ i k, x i k ≠ 0 ∧ p i ∧ m k = d
  let f (k : X) : K := if hit (m k) then 1 else 0
  have hf : LX.At a f := by
    intro k l e
    unfold f
    rw [show m k = m l from LX.at_coord a _ _ e]
  have b k : ‖σ (f k)‖ ≤ 1 := by unfold f; split <;> simp
  have er i k : f k * x i k = if p i then x i k else 0 := by
    by_cases z : x i k = 0
    · simp [z]
    have : hit (m k) ↔ p i := by
      refine ⟨?_, fun h => ⟨i,k,z,h,rfl⟩⟩
      rintro ⟨j,l,h,g,e⟩
      obtain rfl := hx a ha j i l k ((LX.coord_eq_iff ..).mp e) h z
      exact g
    unfold f
    by_cases h : p i <;> simp [this,h]
  have e : (fun k => f k * (∑ i, x i) k) = ∑ i : Subtype p, x i := by
    funext k
    simp only [Finset.sum_apply,Finset.mul_sum,er]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [← e]
  simpa using P.mask hf.pure zero_le_one b (∑ i, x i)

lemma equivalent_blocks [Nonempty I]
    (hs : s.Nonempty) (hx : Apart s LX x) (hL : LX.supp ⊆ s) (z : X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, LX.Local LX e ∧ ∀ j, x i j = z (e j)) :
    P.ρ LX (∑ i, x i) = P.ρ LX z * P.label s I := by
  choose e le he using h
  rw [label, ← P.mul]
  let J := {u : I × X // x u.1 u.2 ≠ 0}
  obtain ⟨a,ha⟩ := hs
  refine P.sparse (fun u : J => u.val.2) (fun u => (e u.val.1 u.val.2, fun _ => u.val.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,k⟩,hi⟩ ⟨⟨j,l⟩,hj⟩ b
    rw [Layout.rel_prod]
    change LX.rel b k l ↔ LX.rel b (e i k) (e j l) ∧ ∀ c : s, b = c → i = j
    by_cases hb : b ∈ s
    · constructor
      · intro r
        obtain rfl := hx b hb i j _ _ r hi hj
        exact ⟨le i b r, by simp⟩
      · rintro ⟨r,g⟩
        obtain rfl := g ⟨b,hb⟩ rfl
        exact ((le i).rel_iff (e i).injective ..).mp r
    · have g : ∀ k l, LX.rel b k l := LX.rel_of_notMem (fun h => hb (hL h))
      exact iff_of_true (g ..) ⟨g .., by rintro c rfl; exact (hb c.prop).elim⟩
  · rintro ⟨⟨i,k⟩,hi⟩
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simpa [shared] using he i k
    · intro j _ hj
      by_contra h
      exact hj (hx a ha _ _ _ _ (LX.refl a k) h hi)
    · simp
  · intro j hn
    rw [Finset.sum_apply] at hn
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨⟨⟨i,j⟩,hi⟩,rfl⟩
  · rintro ⟨j,f⟩ hn
    change z j * shared s I K f ≠ 0 at hn
    obtain ⟨hz,hf⟩ := mul_ne_zero_iff.mp hn
    have hc : ∀ b c, f b = f c := by_contra fun h => hf (ite_eq_right h)
    let i := f ⟨a,ha⟩
    obtain ⟨k,rfl⟩ := (e i).surjective j
    exact ⟨⟨⟨i,k⟩, show x i k ≠ 0 by rwa [he]⟩,Prod.ext rfl (funext fun _ => hc ..)⟩

/-- Direct sum rule on K -/
lemma direct (hv : v.Tight) (hr : P.TriangleBound) (hp : P.Sharp)
    (hs : s.Nonempty) (hx : Apart s LX x) (hL : LX.supp ⊆ s) :
    P.ρ LX (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, P.ρ LX (x i) ^ (width s + t/2)⁻¹ := by
  have key (n) (f : Fin n → I) :
      P.ρ (LX.pow n) (row x (wordType f)) = P.charge LX x (width s + t/2) f := by
    let : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
    rw [charge, ← P.label_eq hv hs hp]
    exact P.equivalent_blocks hs
      ((hx.word n).sub _) ((LX.supp_pow n).trans hL) _
      (fun g => word_equiv _ _ g.property.symm)
  have hw := PeriodRelations.TensorCost.width_nonneg s
  have hu := add_pos_of_nonneg_of_pos hw (half_pos P.tpos)
  have ht := add_pos_of_nonneg_of_pos hw P.tpos
  refine le_antisymm (P.high LX x hu ht (fun n => hr ht le_rfl ((LX.supp_pow n).trans hL))
    (fun n f => (key n f).le)) (P.low LX x hu fun n f => ?_)
  rw [← key, ← P.pow, show tpow (∑ i, x i) n = ∑ g, word x g by
    ext; simp [word,Fintype.prod_sum]]
  exact P.project hs (hx.word n) _

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

section

/-!
## Extending along the embedding by continuity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma dense (σ : K →+* ℂ) (hI : Complex.I ∈ K) : DenseRange σ := by
  let i : K := ⟨_,hI⟩
  have hi : i ^ 2 = -1 := Subtype.ext Complex.I_sq
  obtain ⟨u,hu⟩ : ∃ u, σ u = Complex.I := by
    have h : σ i ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [hi]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact ⟨_,h⟩
    · exact ⟨-i,by rw [map_neg,h,neg_neg]⟩
  intro z
  rw [← Complex.re_add_im z]
  refine Rat.denseRange_cast.induction_on₂ ?_ ?_ z.re z.im
  · exact isClosed_closure.preimage (by fun_prop)
  · exact fun x y => subset_closure ⟨x + y*u,by simp [hu]⟩

private lemma extend_aux {A B : Type} [NormedAddCommGroup B] {e : A → B}
    (he : DenseRange e) {g : B → ℝ} (hg : Tendsto g (𝓝 0) (𝓝 0)) {f : A → ℝ}
    (hf : ∀ x y, dist (f x) (f y) ≤ g (e x - e y)) :
    ∃ F : B → ℝ, Continuous F ∧ ∀ x, F (e x) = f x := by
  let := UniformSpace.comap e inferInstance
  have ie : IsUniformInducing e := ⟨rfl⟩
  have sub : Tendsto (fun x : A × A => e x.1 - e x.2) (uniformity A) (𝓝 0) := by
    have h := ie.uniformContinuous
    unfold UniformContinuous at h
    rw [uniformity_eq_comap_nhds_zero_swapped B, tendsto_comap_iff] at h
    exact h
  have uc : UniformContinuous f := by
    apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => hf ..) (hg.comp sub)
  exact ⟨_, (uniformContinuous_uniformly_extend ie he uc).continuous,
    uniformly_extend_of_ind ie he uc⟩

variable {σ : K →+* ℂ}

lemma dense_vec (hd : DenseRange σ) (X : Type) :
    DenseRange (fun x : X → K => σ ∘ x) := DenseRange.piMap fun _ => hd

lemma LocalPrice.ext_On (P : LocalPrice v (some σ) t) (hd : DenseRange σ)
    (hr : P.TriangleBound) [Finite X] [Nonempty X] (L : Layout Plane X) :
    ∃ F : (X → ℂ) → ℝ, Continuous F ∧ ∀ x : X → K, F (σ ∘ x) = P.ρ L x := by
  let := Fintype.ofFinite X
  let s := L.finite_supp.toFinset
  have hs : L.supp ⊆ s := by simp [s]
  let C : ℝ := 2 ^ (v.overhead s * bits X)
  let u := width s + t
  have hu : 0 < u := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) P.tpos
  let g (z : X → ℂ) := (C * eu z ^ t) ^ u⁻¹
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have z : g 0 = 0 := by
      simp [g,Real.zero_rpow P.tpos.ne',Real.zero_rpow (inv_pos.mpr hu).ne']
    rw [← z]
    have := P.tpos
    have h : Continuous g := by unfold g; fun_prop (disch := positivity)
    exact h.tendsto 0
  let f x := P.ρ L x ^ u⁻¹
  have sub (x y : X → K) : f x - f y ≤ g ((σ ∘ x) - (σ ∘ y)) := by
    have h := hr hu le_rfl hs (x-y) y
    rw [sub_add_cancel] at h
    refine (sub_le_iff_le_add.mpr h).trans ?_
    unfold g
    rw [show (σ ∘ x) - (σ ∘ y) = σ ∘ (x-y) by ext; simp]
    refine Real.rpow_le_rpow (P.nn ..) ((P.upper ..).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (v.bound_any hs _)
      (Real.rpow_nonneg (eu_nonneg _) _)
  have bound (x y) : dist (f x) (f y) ≤ g ((σ ∘ x) - (σ ∘ y)) := by
    rw [Real.dist_eq, abs_le']
    refine ⟨sub x y, ?_⟩
    unfold g
    rw [neg_sub, ← neg_sub (σ ∘ y), eu_neg]
    exact sub y x
  obtain ⟨F,hF,eF⟩ := extend_aux (dense_vec hd X) hg bound
  refine ⟨fun z => F z ^ u, hF.rpow_const (fun _ => .inr hu.le), fun x => ?_⟩
  simp only [eF]
  exact Real.rpow_inv_rpow (P.nn ..) hu.ne'

structure Lens (P : LocalPrice v (some σ) t) where
  dense : DenseRange σ
  reliable : P.TriangleBound
  view {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : (X → ℂ) → ℝ
  cont {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (view L)
  agree {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K) :
    view L (σ ∘ x) = P.ρ L x

lemma lens_exists (P : LocalPrice v (some σ) t) (hd : DenseRange σ)
    (hr : P.TriangleBound) : Nonempty (Lens P) := by
  choose f hc he using fun (X : Type) (_ : Finite X) (_ : Nonempty X) (L : Layout Plane X) =>
    P.ext_On hd hr L
  exact ⟨⟨hd,hr,@f,@hc,@he⟩⟩

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

section
variable [Finite X] [Nonempty X] (L : Layout Plane X)

lemma zero : F.view L 0 = 0 := by
  rw [show (0 : X → ℂ) = σ ∘ (0 : X → K) by ext; simp,F.agree,P.zero]

lemma nn (x) : 0 ≤ F.view L x := by
  refine (dense_vec F.dense X).induction_on x
    (isClosed_le continuous_const (F.cont L)) (fun y => ?_)
  simpa only [F.agree] using P.nn L y

lemma lower (x) (i : X) : ‖x i‖ ^ t ≤ F.view L x := by
  refine (dense_vec F.dense X).induction_on x
    (isClosed_le ((continuous_apply i).norm.rpow_const fun _ => .inr P.tpos.le) (F.cont L))
    (fun y => ?_)
  simpa only [F.agree,Function.comp_apply] using P.lower L y i

lemma pos {x} (hx : x ≠ 0) : 0 < F.view L x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).trans_le (F.lower L x i)

lemma smul (x) (a : ℂ) : F.view L (a • x) = ‖a‖ ^ t * F.view L x := by
  let h := (F.dense.prodMap (dense_vec F.dense X))
  suffices ∀ p : ℂ × (X → ℂ), F.view L (p.1 • p.2) = ‖p.1‖ ^ t * F.view L p.2 from this (a,x)
  intro p
  refine h.induction_on p (isClosed_eq
    ((F.cont L).comp (continuous_fst.smul continuous_snd))
    ((continuous_fst.norm.rpow_const (fun _ => .inr P.tpos.le)).mul
      ((F.cont L).comp continuous_snd))) ?_
  rintro ⟨b,y⟩
  change F.view L (σ b • (σ ∘ y)) = _
  simp only [Prod.map_fst,Prod.map_snd]
  rw [show σ b • (σ ∘ y) = σ ∘ (b • y) by ext; simp,F.agree,F.agree,P.smul]

end

lemma prod [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (L : ∀ i, Layout Plane (A i)) (x) :
    F.view (Layout.pi L) (tpi x) = ∏ i, F.view (L i) (x i) := by
  refine (DenseRange.piMap fun i => dense_vec F.dense (A i)).induction_on x
    (isClosed_eq ((F.cont _).comp ?_)
      (continuous_finsetProd _ fun i _ => (F.cont _).comp (continuous_apply i))) ?_
  · unfold tpi
    fun_prop
  · intro y
    change F.view _ (tpi fun i => σ ∘ y i) = ∏ i, F.view _ (σ ∘ y i)
    rw [show tpi (fun i => σ ∘ y i) = σ ∘ tpi y by ext; simp]
    simp only [F.agree,P.prod]

lemma pow [Finite X] [Nonempty X] (L : Layout Plane X) (x) (n : ℕ) :
    F.view (L.pow n) (tpow x n) = F.view L x ^ n := by
  rw [F.prod]; simp

end Lens

lemma quote_points (hd : DenseRange σ) :
    ∃ d : ℕ → ℂ → K, (∀ n, d n 0 = 0) ∧ ∀ z, Tendsto (fun n => σ (d n z)) atTop (𝓝 z) := by
  choose x hx h using fun z => mem_closure_iff_seq_limit.mp (hd z)
  choose g hg using hx
  refine ⟨fun n z => if z = 0 then 0 else g z n, by simp, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · simpa [hz,hg] using h z

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

variable [Finite X] [Nonempty X] [Fintype I]

lemma sum_transfer (x : I → X → ℂ) (hu : 0 < u)
    (R : ℝ → ℝ → Prop)
    (hc : IsClosed {p : ℝ × ℝ | R p.1 p.2})
    (h : ∀ y : I → X → K, (∀ i j, x i j = 0 → y i j = 0) →
      R (P.ρ LX (∑ i, y i) ^ u⁻¹) (∑ i, P.ρ LX (y i) ^ u⁻¹)) :
    R (F.view LX (∑ i, x i) ^ u⁻¹) (∑ i, F.view LX (x i) ^ u⁻¹) := by
  obtain ⟨d,z,hd⟩ := quote_points F.dense
  let y n i j := d n (x i j)
  have yt i : Tendsto (fun n => σ ∘ y n i) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.mpr fun _ => hd _
  have con := (F.cont LX).rpow_const (fun _ => Or.inr (inv_pos.mpr hu).le)
  have left := (con.tendsto _).comp (tendsto_finsetSum Finset.univ fun i _ => yt i)
  have right := tendsto_finsetSum Finset.univ fun i _ => (con.tendsto _).comp (yt i)
  refine hc.mem_of_tendsto (left.prodMk_nhds right) (Eventually.of_forall fun n => ?_)
  dsimp only [Set.mem_ofPred,Function.comp_apply]
  rw [show ∑ i, σ ∘ y n i = σ ∘ ∑ i, y n i by ext; simp]
  simp only [F.agree]
  exact h _ (by intro i j e; simp [y,e,z])

lemma sum (hL : LX.supp ⊆ s) (x : I → X → ℂ) :
    F.view LX (∑ i, x i) ^ (width s + t)⁻¹ ≤ ∑ i, F.view LX (x i) ^ (width s + t)⁻¹ := by
  have hu := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg s) P.tpos
  exact F.sum_transfer x hu (· ≤ ·) (isClosed_le continuous_fst continuous_snd)
    fun y _ => LocalPrice.Plus.sum hu (F.reliable hu le_rfl hL) y

lemma direct (hv : v.Tight) (hp : P.Sharp)
    {x : I → X → ℂ} (hx : Profile.Block s LX x) (hs : s.Nonempty) (hL : LX.supp ⊆ s) :
    F.view LX (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, F.view LX (x i) ^ (width s + t/2)⁻¹ := by
  have hu := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg s) (half_pos P.tpos)
  exact F.sum_transfer x hu Eq (isClosed_eq continuous_fst continuous_snd)
    fun _ hy => P.direct hv F.reliable hp hs (fun a ha _ _ _ _ r h g =>
      hx a ha _ _ _ _ r (fun e => h (hy _ _ e)) (fun e => g (hy _ _ e))) hL

end Lens
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

end

/-!
## Preserving matrix budgets through completion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ}

private lemma pure_approx (hd : DenseRange σ) {x} (hx : LX.Pure x) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧ ∀ n, LX.Pure (y n) := by
  obtain ⟨d,_,h⟩ := quote_points hd
  obtain ⟨r,a,f,hf,e⟩ := hx
  refine ⟨fun n i => d n a * ∏ j ∈ r, d n (f j i), tendsto_pi_nhds.mpr fun i => ?_,
    fun n => ⟨r,d n a,(fun j i => d n (f j i)),
      (fun j k l h => congrArg _ (hf j k l h)), fun _ => rfl⟩⟩
  simp only [Function.comp_apply,map_mul,map_prod]
  rw [e]
  exact (h _).mul (tendsto_finsetProd _ fun _ _ => h _)

private lemma wire_map (W : Wires Plane) (σ : K →+* ℂ) :
    σ ∘ W.tensor K = W.tensor ℂ := by
  ext
  simp [Wires.tensor,wire,apply_ite σ]

section

variable [Finite X] [Nonempty X]

private lemma supply_approx (hv : v.Good) (hd : DenseRange σ)
    {x a} (h : Supply LX x a) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧
      ∀ n, cold v LX (y n) ≤ 2 ^ a := by
  obtain ⟨W,hw,hr⟩ := h
  let := Fintype.ofFinite W.Index
  obtain ⟨g,hg,e⟩ := (Layout.res_iff ..).mp hr
  obtain ⟨b,hb,p⟩ := pure_approx hd hg
  refine ⟨fun n j => ∑ i, W.tensor K i * b n (i,j), tendsto_pi_nhds.mpr fun j => ?_,
    fun n => ?_⟩
  · simp only [Function.comp_apply,map_sum,map_mul]
    rw [e,←wire_map W σ]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hb _)
  · refine (cold_mono v ((Layout.res_iff W.layout LX (W.tensor K) _).mpr ⟨_,p n,fun _ => rfl⟩)).trans ?_
    rw [cold,wire_map]
    exact hv.supply (W.supply.mono hw)

private lemma short_approx (hv : v.Good) (hd : DenseRange σ)
    (hL : LX.supp ⊆ s) {x a d} (h : ShortSupply LX x a d) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧
      ∀ n, cold v LX (y n) ≤ 2 ^ (a + v.overhead s * d) := by
  obtain ⟨J,_,g,hc,hg,rfl⟩ := h
  choose b hb p using fun j => supply_approx hv hd (hg j)
  refine ⟨fun n => ∑ j, b j n, ?_, fun n => ?_⟩
  · have e n : σ ∘ ∑ j, b j n = ∑ j, σ ∘ b j n := by ext; simp
    simp only [e]
    exact tendsto_finsetSum _ fun j _ => hb j
  · rcases isEmpty_or_nonempty J with he | hn
    · simp only [Fintype.sum_empty, cold_zero]; positivity
    rw [cold, show K.subtype ∘ ∑ j, b j n = ∑ j, K.subtype ∘ b j n by ext; simp]
    exact (v.bound_sum hL (fun j => p j n)).trans
      (TensorHeight.two_mono (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((bits_le_iff ..).mpr hc) (v.overhead_nn _))))

end

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

open scoped Matrix.Norms.L2Operator

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma safe (L : Layout Plane X) (N : Layout Plane Y)
    {M : Matrix X Y K} {b} (h : Op (M.map σ) b) (y) :
    F.view L (M.map σ *ᵥ y) ≤ cold v (L.prod N) (vec M) * b ^ t * F.view N y := by
  refine (dense_vec F.dense _).induction_on y
    (isClosed_le ((F.cont L).comp (continuous_const.matrix_mulVec continuous_id))
      (continuous_const.mul (F.cont N))) ?_
  intro y
  rw [← toss,F.agree,F.agree]
  exact P.safe L N h y

private lemma short (hv : v.Good) (hL : (LX.prod LY).supp ⊆ s)
    {M : Matrix X Y ℂ} {a b d : ℝ}
    (h : ShortSupply (LX.prod LY) (vec M) a d) (hb : Op M b) (y) :
    F.view LX (M *ᵥ y) ≤
      2 ^ (a + v.overhead s * d) * b ^ t * F.view LY y := by
  obtain ⟨g,hg,p⟩ := short_approx hv F.dense hL h
  let A n : Matrix X Y K := Matrix.of fun i j => g n (i,j)
  have ha : Tendsto (fun n => (A n).map σ) atTop (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hg (i,j)
  have bound : ‖M‖ ^ t ≤ b ^ t :=
    Real.rpow_le_rpow (norm_nonneg _) ((op_iff ..).mp hb) P.tpos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (by positivity)) (F.nn ..))
  refine le_of_tendsto_of_tendsto'
    ((((F.cont LX).comp (continuous_id.matrix_mulVec
      (continuous_const (y := y)))).tendsto M).comp ha)
    ((tendsto_const_nhds.mul (ha.norm.rpow_const (Or.inr P.tpos.le))).mul tendsto_const_nhds)
    fun n => ?_
  exact (F.safe LX LY (M := A n) (.norm _) y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (p n) (by positivity)) (F.nn ..))

lemma kernel (hv : v.Good) {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hb : Op M b) (y) :
    F.view LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * F.view LY y := by
  let s := LX.finite_supp.toFinset ∪ LY.finite_supp.toFinset
  let d := v.overhead s
  have cs : Continuous (fun ε : ℝ => 2 ^ (a + ε + d * ε) * b ^ t * F.view LY y) := by
    fun_prop (disch := norm_num)
  rw [show a = a + 0 + d * 0 by ring]
  refine ge_of_tendsto (cs.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨n,hn,g⟩ := ((eventually_gt_atTop 0).and (h ε he)).exists
  let N : Matrix (Fin n → X) (Fin n → Y) ℂ :=
    Matrix.of fun x z => ∏ i, M (x i) (z i)
  have act : N *ᵥ tpow y n = tpow (M *ᵥ y) n := by
    ext x
    simp [tpow,Matrix.mulVec,dotProduct,N,Fintype.prod_sum,Finset.prod_mul_distrib]
  have op : Op N (b ^ n) := by
    simpa [N] using Op.pi (fun _ : Fin n => hb)
  have sup : ((LX.pow n).prod (LY.pow n)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((LX.supp_pow n).trans (by intro i hi; simp [s,hi]))
      ((LY.supp_pow n).trans (by intro i hi; simp [s,hi])))
  have loc : ((LX.pow n).prod (LY.pow n)).Local ((LX.prod LY).pow n)
      (fun u i => (u.1 i,u.2 i)) :=
    fun _ _ _ r i => ⟨r.1 i,r.2 i⟩
  refine le_of_pow_le_pow_left₀ hn.ne' (by
    have := hb.1
    exact mul_nonneg (by positivity) (F.nn ..)) ?_
  rw [mul_pow,mul_pow, Profile.pow_rpow_comm hb.1, ← F.pow, ← F.pow, ← act,
    ← Real.rpow_mul_natCast (by positivity), add_mul, mul_assoc d]
  exact F.short (M := N) hv sup (g.pull loc) op _

end Lens

lemma materialize {P : LocalPrice v (some σ) t} (hp : P.Sharp) (hr : P.TriangleBound)
    (hv : v.Tight) (hI : Complex.I ∈ K) :
    ∃ Q : Thermal t, (∀ f : ℂ → ℂ, (∀ x : K, f x = σ x) → ProfileBound Q v f K) ∧
      ∀ {A : Type} [Finite A] [Nonempty A] (L : Layout Plane A) (x : A → K),
        Q.log L (σ ∘ x) = P.log L x := by
  obtain ⟨F⟩ := lens_exists P (dense σ hI) hr
  let Q : Thermal t := {
    tpos := P.tpos
    ρ := F.view
    nonneg := F.nn
    pos := F.pos
    zero := F.zero
    smul := F.smul
    continuous := F.cont
    prod := F.prod
    kernel := F.kernel hv.good
    sum := fun _ => F.sum
    direct := F.direct hv hp
  }
  refine ⟨Q, fun f e => ⟨?_,?_⟩, fun L x => congrArg Real.log (F.agree L x)⟩
  · intro A _ _ L x hx
    let z (i) : K := ⟨_, hx i⟩
    rw [show f ∘ x = σ ∘ z from funext fun i => e (z i)]
    exact (F.agree L z).trans_le (P.upper L z)
  · intro A B _ _ _ _ L N M h
    let M' : Matrix A B K := Matrix.of fun i j => ⟨_,h i j⟩
    rw [show M.map f = M'.map σ from Matrix.ext fun i j => e (M' i j)]
    exact fun _ h y => F.safe L N h y

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
