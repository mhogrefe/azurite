/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Flags/Pivot.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Specialization.Frame

set_option linter.all false -- as in the upstream build

/-!
# Filtered pivoting over a valuation ring

Induce a frame along an injection or a surjection. The frame is defined over
the ring. A compatible splitting up to a nonzero scalar gives generic strictness.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Matrix Specialization

variable {R m n : Type*}
variable [CommRing R] [Fintype m] [Fintype n]
variable [DecidableEq n]

namespace Pivot

/-! The raw version takes an injective matrix into an m-space
graded by `d`, and orders those degrees via an arbitrary `key`
(so we can reverse it for the dual argument). We multiply on
the right by an invertible matrix, assigning a degree to each
resultant column. Pivot at a row of MINIMAL key, choosing an
entry that divides the whole (remaining) row.
-/

structure Done (d : m → ℕ) (key : ℕ → ℤ) (s : Finset n)
    (B : Matrix m n R) (e : n → ℕ) (L : Matrix n m R) (c : R) : Prop where
  ne : c ≠ 0
  forward : ∀ {i j}, j ∈ s → key (d i) < key (e j) → B i j = 0
  backward : ∀ {j i}, key (e j) < key (d i) → L j i = 0
  pending : ∀ {j i}, j ∉ s → L j i = 0
  split : L * B = diagonal (fun j => if j ∈ s then c else 0)

omit [Fintype m] in
/-- Clear a pivot row. -/
lemma clear
    (B : Matrix m n R) (s : Finset n) (p : m) (j : n) (hj : j ∉ s)
    (hd : ∀ k ∉ s, B p j ∣ B p k) :
    ∃ U : GL n R,
      (∀ k ∈ s, ∀ i, (B * U.val) i k = B i k) ∧
      (∀ i, (B * U.val) i j = B i j) ∧
      (∀ k ∉ s, k ≠ j → (B * U.val) p k = 0) ∧
      (∀ i ∈ s, ∀ k, U.val i k = if i = k then 1 else 0) := by
  choose a ha using hd
  let T : Matrix n n R :=
    of fun i k => if i = j then (if h : k ≠ j ∧ k ∉ s then a k h.2 else 0) else 0
  let U := (IsNilpotent.isUnit_one_sub ⟨2, (pow_two T).trans <| Matrix.ext fun _ _ =>
    Finset.sum_eq_zero fun l _ => by by_cases h : l = j <;> simp [T, h]⟩).unit
  refine ⟨U, fun k hk i => ?_, fun i => ?_, fun k hk hkj => ?_, fun i hi k => ?_⟩
  all_goals simp_all [T, U, Matrix.one_apply, ← ha, (ne_of_mem_of_not_mem · hj), mul_sub,
    Finset.sum_sub_distrib, Matrix.mul_apply]

variable {s : Finset n} {B : Matrix m n R}

lemma pick [Nontrivial R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (d : m → ℕ) (key : ℕ → ℤ) (hs : ∃ j, j ∉ s)
    (mono : ∃ Q : Matrix n m R, Q * B = (1 : Matrix n n R)) :
    ∃ j ∉ s, ∃ p, B p j ≠ 0 ∧
      (∀ i, key (d i) < key (d p) → B i j = 0) ∧
      (∀ k ∉ s, B p j ∣ B p k) := by
  classical
  let X := Finset.univ.filter fun i => ∃ j ∉ s, B i j ≠ 0
  have hx : X.Nonempty := by
    obtain ⟨j, hj⟩ := hs
    obtain ⟨Q, hQ⟩ := mono
    obtain ⟨i, hi⟩ : ∃ i, B i j ≠ 0 := by
      by_contra! h
      have r : (Q * B) j j = 0 := by simp [Matrix.mul_apply, h]
      rw [hQ, one_apply_eq] at r
      exact one_ne_zero r
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hi⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image X (fun i => key (d i)) hx
  obtain ⟨_, j₀, hj₀, nz⟩ := Finset.mem_filter.mp hp
  let : LE R := ⟨(· ∣ ·)⟩
  let : IsTrans R (fun a b => b ≤ a) := ⟨fun _ _ _ h k => dvd_trans k h⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_minimalFor (fun j => B p j) sᶜ
    ⟨j₀, Finset.mem_compl.mpr hj₀⟩
  have hj' := Finset.mem_compl.mp hj
  have div (k : n) (hk : k ∉ s) : B p j ∣ B p k :=
    (total ..).elim id (hjmin (Finset.mem_compl.mpr hk))
  refine ⟨j, hj', p, ne_zero_of_dvd_ne_zero nz (div _ hj₀), ?_, div⟩
  intro i hi
  by_contra h
  exact not_le_of_gt hi (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj', h⟩))

variable {d : m → ℕ} {key : ℕ → ℤ} {e : n → ℕ} {L : Matrix n m R} {c : R}

/-- After clearing, read off a new coordinate for the generic
splitting. Project away the previously processed columns then
read at the pivot row. -/
lemma addPivot [IsDomain R]
    (ok : Done d key s B e L c)
    (j : n) (hj : j ∉ s) (p : m)
    (pivot : B p j ≠ 0)
    (low : ∀ i, key (d i) < key (d p) → B i j = 0)
    (cleared : ∀ k ∉ s, k ≠ j → B p k = 0) :
    ∃ e' L' c', Done d key (insert j s) B e' L' c' := by
  classical
  let P : Matrix m m R := c • (1 : Matrix m m R) - B * L
  refine ⟨Function.update e j (d p), (B p j • L).updateRow j (P p), B p j * c,
    mul_ne_zero pivot ok.ne, fun hk h => ?_, fun {k i} h => ?_, fun hk => ?_, ?_⟩
  · rcases Finset.mem_insert.mp hk with rfl | hk <;> grind [ok.forward, Function.update_apply]
  · by_cases hk : k = j
    · subst k
      have hp : (B * L) p i = 0 := Finset.sum_eq_zero fun k _ => by
        by_cases hk : k ∈ s <;> grind [Done]
      simp [P, hp, one_apply_ne (fun e : p = i => by simp [e] at h)]
    simp_all [ok.backward]
  · simp_all [ok.pending]
  · rw [updateRow_mul, Matrix.smul_mul, ok.split]
    ext k l
    by_cases hk : k = j
    · subst k
      rw [updateRow_self]
      change (P * B) p l = _
      simp only [P, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, ok.split]
      by_cases hl : l ∈ s
      · simp [hl, mul_comm, (ne_of_mem_of_not_mem hl hj).symm]
      obtain rfl | hjl := eq_or_ne j l <;> simp [hl, mul_comm, cleared _ hl, eq_comm, *]
    simp [hk, diagonal_apply]

variable [IsDomain R]

lemma step (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (ok : Done d key s B e L c)
    (mono : ∃ Q : Matrix n m R, Q * B = 1) (hs : ∃ j, j ∉ s) :
    ∃ j ∉ s, ∃ U : GL n R, ∃ e' L' c',
      Done d key (insert j s) (B * U.val) e' L' c' := by
  obtain ⟨j, hj, p, pivot, low, divides⟩ := pick total d key hs mono
  obtain ⟨U, h1, h2, cleared, fix⟩ := clear B s p j hj divides
  have ok' : Done d key s (B * U.val) e L c := by
    refine ⟨ok.ne, ?_, @ok.backward, @ok.pending, ?_⟩
    · intro i k hk h
      rw [h1 k hk, ok.forward hk h]
    · rw [← Matrix.mul_assoc, ok.split]
      ext i k
      rw [diagonal_mul, diagonal_apply]
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi, fix i hi]
        simp
      simp [hi]
  exact ⟨j, hj, U, addPivot ok' j hj p (by rwa [h2])
    (fun i h => by rw [h2, low i h]) cleared⟩

lemma mono (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (d : m → ℕ) (key : ℕ → ℤ)
    (mono : ∃ Q : Matrix n m R, Q * B = 1) :
    ∃ (U : GL n R) (e : n → ℕ),
      ShiftGE (key ∘ d) (key ∘ e) 0 (B * U.val) ∧
        ∃ c : R, c ≠ 0 ∧ ∃ L : Matrix n m R,
          ShiftGE (key ∘ e) (key ∘ d) 0 L ∧
          L * (B * U.val) = c • (1 : Matrix n n R) := by
  classical
  let P (s : Finset n) : Prop := ∃ U : GL n R, ∃ e L c, Done d key s (B * U.val) e L c
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, by simpa [P] using ⟨1, 0, 0, 1, one_ne_zero, by simp, fun _ => rfl, fun _ => rfl, by simp⟩⟩
  obtain ⟨_, U, e, L, c, ok⟩ := Finset.mem_filter.mp hs
  have all (j : n) : j ∈ s := by_contra fun hj => by
    obtain ⟨Q, hQ⟩ := mono
    obtain ⟨k, hk, V, e', L', c', ok'⟩ := step total ok ⟨(U⁻¹).val * Q, by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, Units.inv_mul]⟩ ⟨j, hj⟩
    simpa [Finset.card_insert_of_notMem hk] using hmax (insert k s) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, U * V, e', L', c', by rwa [Units.val_mul, ← Matrix.mul_assoc]⟩)
  exact ⟨U, e, fun i j h => ok.forward (all j) (sub_neg.mp h), c, ok.ne, L,
    fun i j h => ok.backward (sub_neg.mp h),
    Matrix.ext fun i j => by simp [ok.split, diagonal_apply, all, Matrix.one_apply]⟩

end Pivot

@[expose] public section

variable [DecidableEq m]
variable {F : Frame n R} {G : Frame m R} {M : Matrix m n R}

/-- Generic strictness. `true` for mono and `false` for epi. -/
def Strict (mono : Bool) (F : Frame n R) (G : Frame m R) (M : Matrix m n R) : Prop :=
  F.Arrow G M ∧ ∃ c : R, c ≠ 0 ∧ ∃ P, G.Arrow F P ∧
    if mono then P * M = c • (1 : Matrix n n R)
    else M * P = c • (1 : Matrix m m R)

lemma exists_strict_mono [IsDomain R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (mono : ∃ Q : Matrix n m R, Q * M = 1) (G : Frame m R) :
    ∃ F, Strict true F G M := by
  obtain ⟨Q, hQ⟩ := mono
  have mono' : Q * G.mat * (G.coor * M) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.mat, G.mat_mul_coor, Matrix.one_mul, hQ]
  obtain ⟨U, e, hm, c, hc, L, hL, split⟩ :=
    Pivot.mono total G.degree (fun i => -(i : ℤ)) ⟨_, mono'⟩
  let F : Frame n R := ⟨e, U⟩
  refine ⟨F, hm, c, hc, F.mat * L * G.coor, ?_, ?_⟩
  · rw [Frame.Arrow, Frame.twist_untwist]
    exact hL
  · rw [ite_eq_left rfl]
    change L * F.Twist G M = _ at split
    rw [← Frame.untwist F F (_ * M), F.twist_mul G, Frame.twist_untwist,
      split, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, F.mat_mul_coor]

lemma exists_strict_epi [IsDomain R] (total : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (epi : ∃ Q : Matrix n m R, M * Q = 1) (F : Frame n R) :
    ∃ G, Strict false F G M := by
  obtain ⟨Q, hQ⟩ := epi
  have mono : (F.coor * Q)ᵀ * (M * F.mat)ᵀ = 1 := by
    rw [← transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.mat,
      F.mat_mul_coor, Matrix.one_mul, hQ, transpose_one]
  obtain ⟨U, e, hm, c, hc, L, hL, split⟩ :=
    Pivot.mono total F.degree (fun i => (i : ℤ)) ⟨_, mono⟩
  let G : Frame m R := ⟨e, ⟨(U⁻¹).valᵀ, U.valᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩⟩
  have twist : (F.Twist G M)ᵀ = (M * F.mat)ᵀ * U.val := by
    rw [Frame.Twist, show G.coor = U.valᵀ from rfl, Matrix.mul_assoc,
      transpose_mul, transpose_transpose]
  rw [← twist] at hm split
  have split' := congrArg Matrix.transpose split
  rw [transpose_mul, transpose_transpose, transpose_smul, transpose_one] at split'
  refine ⟨G, ?_, c, hc, F.mat * Lᵀ * G.coor, ?_, ?_⟩
  · intro i j h
    exact hm (i := j) (j := i) (sub_neg.mpr (neg_lt_neg_iff.mp (sub_neg.mp h)))
  · rw [Frame.Arrow, Frame.twist_untwist]
    intro i j h
    exact hL (i := j) (j := i) (sub_neg.mpr (neg_lt_neg_iff.mp (sub_neg.mp h)))
  · rw [ite_eq_right (by decide)]
    rw [← Frame.untwist G G (M * _), G.twist_mul F, Frame.twist_untwist,
      split', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, G.mat_mul_coor]

variable {S : Type*} [CommRing S] {mono : Bool}

lemma twist_smul (c : R) :
    F.Twist G (c • M) = c • F.Twist G M := by
  rw [Frame.Twist, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma arrow_smul (h : F.Arrow G M) (c : R) : F.Arrow G (c • M) := by
  rw [Frame.Arrow, twist_smul]
  exact h.smul c

lemma arrow_map (h : F.Arrow G M) (φ : R →+* S) :
    (F.map φ).Arrow (G.map φ) (M.map φ) := by
  rw [Frame.Arrow, ← Frame.map_twist]
  exact h.map' φ (map_zero φ)

lemma Strict.map (h : Strict mono F G M) (φ : R →+* S)
    (inj : Function.Injective φ) :
    Strict mono (F.map φ) (G.map φ) (M.map φ) := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  refine ⟨arrow_map h φ, φ c, by simpa using inj.ne hc, P.map φ, arrow_map hP φ, ?_⟩
  split_ifs at split ⊢ <;>
    rw [← Matrix.map_mul, split,
      Matrix.map_smulₛₗ φ φ c (map_mul φ c),
      Matrix.map_one φ (map_zero φ) (map_one φ)]

lemma exists_surj {M : Matrix m n ℂ}
    (epi : ∃ Q : Matrix n m ℂ, M * Q = 1)
    (F : Frame n ℂ) :
    ∃ G, F.Surj G M := by
  have total (x y : ℂ) : x ∣ y ∨ y ∣ x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact .inl ((isUnit_iff_ne_zero.mpr hx).dvd)
  obtain ⟨G, h, c, hc, P, hP, split⟩ := exists_strict_epi total epi F
  refine ⟨G, h, c⁻¹ • P, arrow_smul hP _, ?_⟩
  rw [ite_eq_right (by decide)] at split
  rw [Matrix.mul_smul, split, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {d : ℕ} {v : n → R}

lemma arrow_mem (h : F.Arrow G M) (hv : F.Mem d v) :
    G.Mem d (M *ᵥ v) := by
  intro i hi
  rw [mulVec_mulVec,
    show G.coor * M = F.Twist G M * F.coor by
      rw [Frame.Twist, Matrix.mul_assoc _ F.mat, F.mat_mul_coor, Matrix.mul_one],
    ← mulVec_mulVec]
  apply Finset.sum_eq_zero
  intro j _
  change F.Twist G M i j * (F.coor *ᵥ v) j = 0
  rcases lt_or_ge d (F.degree j) with h' | h'
  · rw [hv j h', mul_zero]
  rw [h (i := i) (j := j) (by dsimp only; omega), zero_mul]

lemma mem_unscale [IsDomain R] {c : R} (hc : c ≠ 0)
    (h : F.Mem d (c • v)) : F.Mem d v := by
  intro i hi
  have e := h i hi
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hc

lemma Strict.mem_mono [IsDomain R] (h : Strict true F G M)
    (hv : G.Mem d (M *ᵥ v)) :
    F.Mem d v := by
  obtain ⟨_, c, hc, P, hP, split⟩ := h
  have h := arrow_mem hP hv
  rw [ite_eq_left rfl] at split
  rw [mulVec_mulVec, split, smul_mulVec, one_mulVec] at h
  exact mem_unscale hc h

lemma Strict.mem_epi (h : Strict false F G M)
    {w : m → R} (hw : G.Mem d w) :
    ∃ c : R, c ≠ 0 ∧ ∃ v, F.Mem d v ∧ M *ᵥ v = c • w := by
  obtain ⟨_, c, hc, P, hP, split⟩ := h
  rw [ite_eq_right (by decide)] at split
  refine ⟨c, hc, _, arrow_mem hP hw, ?_⟩
  rw [mulVec_mulVec, split, smul_mulVec, one_mulVec]

lemma surj_mem (h : F.Surj G M)
    {w : m → R} (hw : G.Mem d w) :
    ∃ v, F.Mem d v ∧ M *ᵥ v = w := by
  obtain ⟨_, P, hP, split⟩ := h
  refine ⟨_, arrow_mem hP hw, ?_⟩
  rw [mulVec_mulVec, split, one_mulVec]

lemma mem_map (h : F.Mem d v) (φ : R →+* S) :
    (F.map φ).Mem d (φ ∘ v) := by
  intro i hi
  rw [Frame.coor_map, ← RingHom.map_mulVec, h i hi, map_zero]

lemma lift_mem (φ : R →+* S) (σ : S →+* R) (split : ∀ x, φ (σ x) = x)
    (w : n → S) (h : (F.map φ).Mem d w) :
    ∃ v, F.Mem d v ∧ φ ∘ v = w := by
  let x := σ ∘ ((F.map φ).coor *ᵥ w)
  refine ⟨F.mat *ᵥ x, ?_, ?_⟩
  · intro i hi
    rw [mulVec_mulVec, F.coor_mul_mat, one_mulVec]
    exact (congrArg σ (h i hi)).trans (map_zero σ)
  funext i
  have e : φ ∘ x = (F.map φ).coor *ᵥ w := funext fun i => split _
  rw [Function.comp_apply, RingHom.map_mulVec, e, ← Frame.mat_map,
    mulVec_mulVec, Frame.mat_mul_coor, one_mulVec]

/-- TravelEstimate a frame in new ambient coordinates (the coordinate system
presented by the second frame). -/
def inCoords (F A : Frame n R) : Frame n R where
  degree := F.degree
  basis := A.basis⁻¹ * F.basis

variable (A : Frame n R) (B : Frame m R)

lemma coords_mat : (inCoords F A).mat = A.coor * F.mat := rfl

lemma coords_coor : (inCoords F A).coor = F.coor * A.mat := rfl

lemma map_coords (φ : R →+* S) :
    (inCoords F A).map φ = inCoords (F.map φ) (A.map φ) := by
  refine Frame.ext rfl ?_
  apply Units.ext
  change ((inCoords F A).map φ).mat = (inCoords (F.map φ) (A.map φ)).mat
  rw [Frame.mat_map, coords_mat, coords_mat, Matrix.map_mul,
    Frame.mat_map, Frame.coor_map]

lemma coords_mem :
    (inCoords F A).Mem d v ↔ F.Mem d (A.mat *ᵥ v) := by
  simp only [Frame.Mem, coords_coor, mulVec_mulVec]
  rfl

lemma arrow_coords (h : F.Arrow G M) :
    (inCoords F A).Arrow (inCoords G B) (A.Twist B M) := by
  rw [Frame.Arrow, Frame.Twist, coords_mat, coords_coor,
    ← Matrix.mul_assoc, Matrix.mul_assoc G.coor, Matrix.mul_assoc G.coor,
    Frame.untwist]
  exact h

lemma Strict.coords (h : Strict mono F G M) :
    Strict mono (inCoords F A) (inCoords G B) (A.Twist B M) := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  refine ⟨arrow_coords A B h, c, hc, B.Twist A P, arrow_coords B A hP, ?_⟩
  split_ifs at split ⊢ <;> rw [← Frame.twist_mul, split, twist_smul, Frame.twist_one]

lemma surj_coords (h : F.Surj G M) :
    (inCoords F A).Surj (inCoords G B) (A.Twist B M) := by
  obtain ⟨h, P, hP, split⟩ := h
  refine ⟨arrow_coords A B h, B.Twist A P, arrow_coords B A hP, ?_⟩
  rw [← Frame.twist_mul, split, Frame.twist_one]

end

end OAI.NumberTheory.Transcendence.Schanuel.Flags
