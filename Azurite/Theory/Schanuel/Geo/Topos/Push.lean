/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Geo/Topos/Push.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Geo.Topos.Linear

set_option linter.all false -- as in the upstream build

/-!
# Direct image

For a geometric morphism `f`, `f.pushSheets a` on `f.Push a`.
Elements are represented by sections over inverse images of charts.
We give operations, adjunction, additivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {p : S.pt} {U V : S.Obj}

lemma exists_sec (a : Sheets A) (x : A p) :
    ∃ (U : S.Obj) (y : S.ptOver U p) (s : a.Sec U), s p y = x := by
  obtain ⟨U,y,s,hs,e⟩ := a.exists_good x
  exact ⟨U,y,a.mkSec s hs,e⟩

lemma exists_sec_over (a : Sheets A) (x : S.ptOver U p) (t : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : a.Sec V, s p y = t := by
  obtain ⟨V,y,i,e,s,hs,e'⟩ := a.exists_good_over x t
  exact ⟨V,y,i,e,a.mkSec s hs,e'⟩

lemma local_res_eq (x : S.ptOver U p) (s t : a.Sec U) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ s.res i = t.res i := by
  obtain ⟨V,y,i,e,h⟩ := a.local_eq s.good t.good x h
  exact ⟨V,y,i,e,by ext; apply h⟩

section

variable {Z : Type*}
variable (g : ∀ U, S.ptOver U p → a.Sec U → Z)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
  g V y (s.res i) = g U (S.map i p y) s)
include h

lemma exists_secLift (v : A p) :
    ∃ z, ∀ U x (s : a.Sec U), s p x = v → z = g U x s := by
  obtain ⟨U,x,s,rfl⟩ := a.exists_sec v
  refine ⟨g U x s, fun V y t he => ?_⟩
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← h, ← h]
  obtain ⟨W',z',k,rfl,e⟩ := local_res_eq z (s.res i) (t.res j) he.symm
  rw [← h, ← h, e]

def secLift (v : A p) : Z := (exists_secLift g h v).choose

lemma secLift_app (x : S.ptOver U p) (s : a.Sec U) :
    secLift g h (s p x) = g U x s :=
  (exists_secLift g h _).choose_spec _ _ _ rfl

end

variable (g : ∀ U, a.Sec U → b.Sec U)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) s, g V (s.res i) = (g U s).res i)

/-- Natural transformations define maps. -/
def ofCharts : a.Hom b where
  app p := secLift (fun U x s => g U s p x)
    (fun _ _ i _ _ => by rw [h]; rfl)
  map _ s hs := (g _ (a.mkSec s hs)).good.congr fun _ x =>
    by symm; exact secLift_app _ _ x (a.mkSec s hs)

lemma ofCharts_app (x : S.ptOver U p) (s : a.Sec U) :
    ofCharts g h p (s p x) = g U s p x :=
  by simp [ofCharts, secLift_app]

lemma ofCharts_comp (s : a.Sec U) :
    (ofCharts g h).comp s = g U s := by ext; exact ofCharts_app g h _ _

end Sheets

namespace Geom

universe u v w

variable {S : Site.{u}} {T : Site.{v}} (f : Geom S T)
variable {A : S.pt → Type w} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}

def pushSetsPre (a : Sheets A) : T.Objᵒᵖ ⥤ Type (max u w) where
  obj U := (f.over U.unop).Hom a
  map i := ↾(fun s => s.comp (f.overHom i.unop))
  map_id U := by
    ext s p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s p x
    exact congrArg (s p) (T.map_comp ..)

def Push (a : Sheets A) (q : T.pt) : Type (max u v w) :=
  T.Stalk (f.pushSetsPre a) q

def pushSheets (a : Sheets A) : Sheets (f.Push a) :=
  T.assocSheets (f.pushSetsPre a)

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

def pushGerm (x : T.ptOver U q) (s : (f.over U).Hom a) : f.Push a q :=
  T.germ (f.pushSetsPre a) x s

lemma pushGerm_res (i : V ⟶ U) (y : T.ptOver V q) (s : (f.over U).Hom a) :
    f.pushGerm y (s.comp (f.overHom i)) = f.pushGerm (T.map i q y) s :=
  T.germ_map (f.pushSetsPre a) i y s

lemma pushGerm_surj (z : f.Push a q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a), f.pushGerm x s = z :=
  T.germ_surj (f.pushSetsPre a) z

lemma pushGerm_surj₂ (z : f.Push a q) (z' : f.Push b q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' :=
  T.germ_surj₂ (f.pushSetsPre a) (f.pushSetsPre b) z z'

lemma pushGerm_surj₃ (z : f.Push a q) (z' : f.Push b q) (z'' : f.Push c q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b)
      (u : (f.over U).Hom c),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' ∧ f.pushGerm x u = z'' :=
  T.germ_surj₃ (f.pushSetsPre a) (f.pushSetsPre b) (f.pushSetsPre c) z z' z''

lemma pushGerm_good (s : (f.over U).Hom a) :
    (f.pushSheets a).Good (fun _ x => f.pushGerm x s) :=
  T.germ_good (f.pushSetsPre a) s

def pushSec (s : (f.over U).Hom a) : (f.pushSheets a).Sec U :=
  Sheets.mkSec _ _ (f.pushGerm_good s)

def pushLift {Z : Type*} (g : ∀ U, T.ptOver U q → (f.over U).Hom a → Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s, g V y (s.comp (f.overHom i)) = g U (T.map i q y) s) :
    f.Push a q → Z :=
  T.germLift (f.pushSetsPre a) g h

def counit (a : Sheets A) : (f.pullSheets (f.pushSheets a)).Hom a where
  app p := f.pushLift (fun _ x s => s p x) (by intros; rfl)
  map := T.pull_assoc_map (f.pushSetsPre a) f (fun U (s : (f.over U).Hom a) => s.map)

variable {D : T.pt → Type*} {d : Sheets D}

def transpose (s : (f.pullSheets d).Hom a) : d.Hom (f.pushSheets a) :=
  Sheets.ofCharts (fun _ t => f.pushSec (s.comp (f.pullSec t)))
    (fun _ _ i t => by
      ext; exact f.pushGerm_res i _ (s.comp (f.pullSec t)))

lemma transpose_app (s : (f.pullSheets d).Hom a) (x : T.ptOver U q) (t : d.Sec U) :
    f.transpose s q (t q x) = f.pushGerm x (s.comp (f.pullSec t)) := by
  rw [transpose, Sheets.ofCharts_app]
  rfl

lemma counit_transpose (s : (f.pullSheets d).Hom a) (p : S.pt) (x : D (f p)) :
    f.counit a p (f.transpose s (f p) x) = s p x := by
  obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
  rw [transpose_app]
  rfl

lemma transpose_counit (a : Sheets A) :
    f.transpose (f.counit a) = (f.pushSheets a).id := by
  ext q x
  obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj x
  exact f.transpose_app _ x (f.pushSec s)

def fromPushSec (s : (f.pushSheets a).Sec U) : (f.over U).Hom a :=
  (f.counit a).comp (f.pullSec s)

lemma pushGerm_fromPushSec (x : T.ptOver U q) (s : (f.pushSheets a).Sec U) :
    f.pushGerm x (f.fromPushSec s) = s q x := by
  have h := f.transpose_app (f.counit a) x s
  rw [transpose_counit] at h
  exact h.symm

@[simp] lemma pushSec_fromPushSec (s : (f.pushSheets a).Sec U) :
    f.pushSec (f.fromPushSec s) = s := by
  ext; exact f.pushGerm_fromPushSec ..

def adj (d : Sheets D) (a : Sheets A) :
    (f.pullSheets d).Hom a ≃ d.Hom (f.pushSheets a) where
  toFun := f.transpose
  invFun s := (f.counit a).comp (f.pullHom s)
  left_inv _ := by ext; exact f.counit_transpose ..
  right_inv s := by
    ext q x
    obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
    rw [transpose_app]
    exact f.pushGerm_fromPushSec x (s.comp t)

def pushHom (u : a.Hom b) : (f.pushSheets a).Hom (f.pushSheets b) where
  app _ := f.pushLift (fun _ x s => f.pushGerm x (u.comp s))
    (fun _ _ i _ s => f.pushGerm_res i _ (u.comp s))
  map := T.assoc_map (f.pushSetsPre a) (fun _ s => f.pushGerm_good (u.comp s))

def pushGlobal {s : ∀ p, A p} (h : a.Global s) : (f.pushSheets a).Sections :=
  f.transpose ⟨fun p _ => s p, fun _ _ _ => h _⟩

lemma pushGlobal_app {s : ∀ p, A p} (h : a.Global s) (x : T.ptOver U q) :
    f.pushGlobal h q () =
      f.pushGerm x ⟨fun p _ => s p, fun _ _ _ => h _⟩ :=
  f.transpose_app _ x ((Sheets.const T Unit).mkSec _ (Sheets.global_const T () U))

end Geom

namespace Sheets

def Map₂.post {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)
    {D : S.pt → Type*} {d : Sheets D}
    (s : d.Hom a) (t : d.Hom b) : d.Hom c :=
  ⟨fun p x => m p (s p x) (t p x), fun _ _ hu => h (s.map hu) (t.map hu)⟩

end Sheets

namespace Geom

variable (f : Geom S T)
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {p : S.pt} {q : T.pt}

section

variable {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)

def pushOp₂ (q : T.pt) : f.Push a q → f.Push b q → f.Push c q :=
  T.germLift₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ x s t => f.pushGerm x (h.post s t))
    (fun _ _ i y s t => f.pushGerm_res i y (h.post s t))

lemma pushOp₂_germ (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b) :
    f.pushOp₂ h q (f.pushGerm x s) (f.pushGerm x t) = f.pushGerm x (h.post s t) := by
  erw [pushOp₂, pushGerm, pushGerm, Site.germLift₂_germ]

lemma map_pushOp₂ : (f.pushSheets a).Map₂ (f.pushSheets b) (f.pushSheets c) (f.pushOp₂ h) :=
  T.assoc_map₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ s t => (f.pushGerm_good (h.post s t)).congr (fun _ x => (f.pushOp₂_germ h x s t).symm))

lemma counit_pushOp₂ (x : f.Push a (f p)) (y : f.Push b (f p)) :
    f.counit c p (f.pushOp₂ h (f p) x y) = m p (f.counit a p x) (f.counit b p y) := by
  obtain ⟨U,x,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [pushOp₂_germ]
  rfl

end

section

variable [∀ p, AddCommGroup (A p)]

@[implicit_reducible]
def pushAbPre (a : Sheets A) [a.Additive] : T.Objᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ((f.over U.unop).Hom a)
  map i := AddCommGrpCat.ofHom {
    toFun := fun s => s.comp (f.overHom i.unop)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_id U := by
    ext s p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s p x
    exact congrArg (s p) (T.map_comp ..)

variable [ha : a.Additive]

instance : AddCommGroup (f.Push a q) :=
  let x := (T.inhabited q).choose_spec.some
  { (inferInstance : AddCommGroup (T.AbStalk (f.pushAbPre a) q)) with
    zero := f.pushGerm x 0
    add := f.pushOp₂ (a := a) (b := a) (c := a) ha.add q
    neg := f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q
    sub := fun y z =>
      f.pushOp₂ (a := a) (b := a) (c := a) ha.add q y
        (f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q z)
    nsmul := fun n => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar n⟩ q
    zsmul := fun z => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar z⟩ q }

instance : (f.pushSheets a).Additive :=
  (T.assocAb (f.pushAbPre a)).additive

def pushGermAdd (x : T.ptOver U q) : (f.over U).Hom a →+ f.Push a q :=
  T.abGerm (f.pushAbPre a) x

@[simp] lemma pushGerm_zero (x : T.ptOver U q) :
    f.pushGerm (a := a) x 0 = 0 := map_zero (f.pushGermAdd x)

@[simp] lemma pushGerm_add (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s+t) = f.pushGerm x s + f.pushGerm x t :=
  map_add (f.pushGermAdd x) s t

@[simp] lemma counit_zero (p : S.pt) : f.counit a p 0 = 0 := by
  obtain ⟨U,⟨x⟩⟩ := T.inhabited (f p)
  rw [← f.pushGerm_zero x]
  rfl

@[simp] lemma counit_add (x y : f.Push a (f p)) :
    f.counit a p (x+y) = f.counit a p x + f.counit a p y := by
  obtain ⟨U,z,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [← pushGerm_add]
  rfl

end

end Geom

end OAI.NumberTheory.Transcendence
