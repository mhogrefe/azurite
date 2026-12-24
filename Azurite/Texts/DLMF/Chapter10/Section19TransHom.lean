/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransDeriv

@[expose] public section

/-!
# Rotation homogeneity of `P_k`, `Q_k`, `R_k`, `S_k`

For `ω³ = 1`: `P_k(ωa) = ω^k P_k(a)`, `Q_k(ωa) = ω^{k+2} Q_k(a)`, `R_k(ωa) = ω^k R_k(a)`,
`S_k(ωa) = ω^k S_k(a)` for every `k` (DLMF's printed polynomials contain only the powers
`a^j`, `j ≡ k`, resp. `j ≡ k + 2 (mod 3)`). The invariance of `s³/6 + as` under
`(a, s) ↦ (ωa, ω²s)` gives `c_j ↦ ω^j c_j`, `e_k ↦ ω^k e_k`; coefficientwise, the coefficient of
`s^i` in `e_k` has weight `k + i` (`BHom`). The reduction `s^m ↦ α_m F + β_m F′` has weights
`α_m : 2m`, `β_m : 2m + 1` (`qhom_transAlBe`).

This is used to transfer the transition-region expansions across `ph ν = π`.
-/

open Complex

namespace Azurite.DLMF

variable {ω : ℂ}

/-- `p(ωz) = ω^r p(z)`. -/
def QHom (ω : ℂ) (p : QPoly) (r : ℕ) : Prop := ∀ z, tlEval p (ω * z) = ω ^ r * tlEval p z

theorem pow_mod_three (hω : ω ^ 3 = 1) (r : ℕ) : ω ^ r = ω ^ (r % 3) := by
  conv_lhs => rw [← Nat.div_add_mod r 3, pow_add, pow_mul, hω, one_pow, one_mul]

theorem qhom_nil (r : ℕ) : QHom ω [] r := fun z => by simp

theorem qhom_mod (hω : ω ^ 3 = 1) {p : QPoly} {r r' : ℕ} (h : QHom ω p r) (hr : r % 3 = r' % 3) :
    QHom ω p r' := fun z => by rw [h z, pow_mod_three hω r, pow_mod_three hω r', hr]

theorem qhom_add {p q : QPoly} {r : ℕ} (hp : QHom ω p r) (hq : QHom ω q r) :
    QHom ω (tlAdd p q) r := fun z => by rw [tlEval_add, tlEval_add, hp, hq]; ring

theorem qhom_scale (c : ℚ) {p : QPoly} {r : ℕ} (hp : QHom ω p r) : QHom ω (tlScale c p) r :=
  fun z => by rw [tlEval_scale, tlEval_scale, hp]; ring

theorem qhom_mul {p q : QPoly} {r t : ℕ} (hp : QHom ω p r) (hq : QHom ω q t) :
    QHom ω (tlMul p q) (r + t) := fun z => by rw [tlEval_mul, tlEval_mul, hp, hq]; ring

theorem qhom_norm {p : QPoly} {r : ℕ} (hp : QHom ω p r) : QHom ω (tlNorm p) r :=
  fun z => by rw [tlEval_norm, tlEval_norm, hp]

theorem qhom_const (c : ℚ) : QHom ω [c] 0 := fun z => by simp

theorem qhom_lin (c : ℚ) : QHom ω [0, c] 1 := fun z => by simp; ring

theorem qhom_deriv (hω : ω ^ 3 = 1) {p : QPoly} {r : ℕ} (hp : QHom ω p r) :
    QHom ω (tlDeriv p) (r + 2) := fun z => by
  have h1 : HasDerivAt (fun z => tlEval p (ω * z)) (tlEval (tlDeriv p) (ω * z) * ω) z :=
    (hasDerivAt_tlEval p (ω * z)).comp z ((hasDerivAt_id z).const_mul ω |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun z => ω ^ r * tlEval p z) (ω ^ r * tlEval (tlDeriv p) z) z :=
    (hasDerivAt_tlEval p z).const_mul _
  have h3 : (fun z => tlEval p (ω * z)) = fun z => ω ^ r * tlEval p z := funext hp
  rw [h3] at h1
  have := h1.unique h2
  calc tlEval (tlDeriv p) (ω * z) = ω ^ 2 * (tlEval (tlDeriv p) (ω * z) * ω) := by
        linear_combination (-tlEval (tlDeriv p) (ω * z)) * hω
    _ = ω ^ (r + 2) * tlEval (tlDeriv p) z := by rw [this]; ring

/-! ### `BPoly`: the coefficient of `s^i` has weight `t + i` -/

/-- The coefficient of `s^i` is `QHom` of weight `t + i`. -/
def BHom (ω : ℂ) : BPoly → ℕ → Prop
  | [], _ => True
  | c :: e, t => QHom ω c t ∧ BHom ω e (t + 1)

theorem bhom_mod (hω : ω ^ 3 = 1) {e : BPoly} {t t' : ℕ} (h : BHom ω e t) (ht : t % 3 = t' % 3) :
    BHom ω e t' := by
  induction e generalizing t t' with
  | nil => trivial
  | cons c e ih => exact ⟨qhom_mod hω h.1 ht, ih h.2 (by omega)⟩

theorem bhom_add {e f : BPoly} {t : ℕ} (he : BHom ω e t) (hf : BHom ω f t) :
    BHom ω (tlBAdd e f) t := by
  induction e generalizing f t with
  | nil => cases f <;> simpa [tlBAdd] using hf
  | cons c e ih =>
    cases f with
    | nil => simpa [tlBAdd] using he
    | cons d f => exact ⟨qhom_add he.1 hf.1, ih he.2 hf.2⟩

theorem bhom_scale (c : ℚ) {e : BPoly} {t : ℕ} (he : BHom ω e t) : BHom ω (tlBScale c e) t := by
  induction e generalizing t with
  | nil => trivial
  | cons d e ih => exact ⟨qhom_scale c he.1, ih he.2⟩

theorem bhom_mulq {c : QPoly} {r : ℕ} (hc : QHom ω c r) {e : BPoly} {t : ℕ} (he : BHom ω e t) :
    BHom ω (tlBMulq c e) (r + t) := by
  induction e generalizing t with
  | nil => trivial
  | cons d e ih => exact ⟨qhom_mul hc he.1, by simpa [tlBMulq, Nat.add_assoc] using ih he.2⟩

theorem bhom_mul {e f : BPoly} {t u : ℕ} (he : BHom ω e t) (hf : BHom ω f u) :
    BHom ω (tlBMul e f) (t + u) := by
  induction e generalizing t with
  | nil => trivial
  | cons c e ih =>
    simp only [tlBMul]
    refine bhom_add (bhom_mulq he.1 hf) ⟨qhom_nil _, ?_⟩
    have := ih he.2
    rwa [show t + 1 + u = t + u + 1 by omega] at this

theorem bhom_mono (hω : ω ^ 3 = 1) {c : QPoly} {r : ℕ} (hc : QHom ω c r) (j : ℕ) {t : ℕ}
    (ht : (t + j) % 3 = r % 3) : BHom ω (tlBMono c j) t := by
  induction j generalizing t with
  | zero => exact ⟨qhom_mod hω hc (by simpa using ht.symm), trivial⟩
  | succ j ih => exact ⟨qhom_nil _, ih (by omega)⟩

theorem bhom_transC (hω : ω ^ 3 = 1) (j : ℕ) : BHom ω (transC j) j :=
  bhom_add (bhom_mono hω (qhom_const _) _ (by omega)) (bhom_mono hω (qhom_lin _) _ (by omega))

theorem bhom_foldr_add {l : List BPoly} {t : ℕ} (h : ∀ e ∈ l, BHom ω e t) :
    BHom ω (l.foldr tlBAdd []) t := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    exact bhom_add (h e (by simp)) (ih fun e he => h e (by simp [he]))

theorem bhom_transNext (hω : ω ^ 3 = 1) {l : List BPoly} {k : ℕ}
    (hl : ∀ i < k, BHom ω (l.getD i []) i) : BHom ω (transNext l k) k := by
  refine bhom_foldr_add fun e he => ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  refine bhom_scale _ (bhom_mod hω (bhom_mul (bhom_transC hω (i + 1)) (hl (k - 1 - i) (by omega)))
    (by omega))

theorem bhom_transE (hω : ω ^ 3 = 1) (k : ℕ) : BHom ω (transE k) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact ⟨qhom_const 1, trivial⟩
    · rw [transE_succ]
      refine bhom_scale _ (bhom_transNext hω fun i hi => ?_)
      rw [transEList_getD k i (by omega)]
      exact ih i (by omega)

theorem bhom_transED (hω : ω ^ 3 = 1) (k : ℕ) : BHom ω (transED k) (k + 2) := by
  refine bhom_foldr_add fun e he => ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨m, hm, rfl⟩ := he
  exact bhom_mod hω (bhom_mul (t := m + 2) (bhom_mono hω (qhom_const _) _ (by omega))
    (bhom_transE hω (k - m))) (by omega)

/-! ### The reduction -/

theorem qhom_transAlBe (hω : ω ^ 3 = 1) (m : ℕ) :
    QHom ω (transAlBe m).1 (2 * m) ∧ QHom ω (transAlBe m).2 (2 * m + 1) := by
  induction m with
  | zero => exact ⟨qhom_const 1, qhom_nil _⟩
  | succ m ih =>
    refine ⟨qhom_add (qhom_mod hω (qhom_deriv hω ih.1) (by omega))
        (qhom_mod hω (qhom_mul (qhom_lin (-2)) ih.2) (by omega)),
      qhom_add (qhom_mod hω ih.1 (by omega)) (qhom_mod hω (qhom_deriv hω ih.2) (by omega))⟩

theorem qhom_transReduceAux (hω : ω ^ 3 = 1) {e : BPoly} {m t : ℕ} (he : BHom ω e t) :
    QHom ω (transReduceAux m e).1 (t + 2 * m) ∧ QHom ω (transReduceAux m e).2 (t + 2 * m + 1) := by
  induction e generalizing m t with
  | nil => exact ⟨qhom_nil _, qhom_nil _⟩
  | cons c e ih =>
    obtain ⟨h1, h2⟩ := ih (m := m + 1) he.2
    obtain ⟨a1, a2⟩ := qhom_transAlBe hω m
    exact ⟨qhom_add (qhom_mul he.1 a1) (qhom_mod hω h1 (by omega)),
      qhom_add (qhom_mod hω (qhom_mul he.1 a2) (by omega)) (qhom_mod hω h2 (by omega))⟩

/-! ### The coefficients -/

theorem tlEval_transPq_rot (hω : ω ^ 3 = 1) (k : ℕ) (z : ℂ) :
    tlEval (transPq k) (ω * z) = ω ^ k * tlEval (transPq k) z :=
  qhom_norm (qhom_mod hω (qhom_transReduceAux hω (m := 0) (bhom_transE hω k)).1 (by omega)) z

theorem tlEval_transQq_rot (hω : ω ^ 3 = 1) (k : ℕ) (z : ℂ) :
    tlEval (transQq k) (ω * z) = ω ^ (k + 2) * tlEval (transQq k) z :=
  qhom_norm (qhom_scale _ (qhom_mod hω
    (qhom_transReduceAux hω (m := 0) (bhom_transE hω (k + 1))).2 (by omega))) z

theorem tlEval_transRq_rot (hω : ω ^ 3 = 1) (k : ℕ) (z : ℂ) :
    tlEval (transRq k) (ω * z) = ω ^ k * tlEval (transRq k) z :=
  qhom_norm (qhom_mod hω (qhom_transReduceAux hω (m := 0) (bhom_transED hω k)).2 (by omega)) z

theorem tlEval_transSq_rot (hω : ω ^ 3 = 1) (k : ℕ) (z : ℂ) :
    tlEval (transSq k) (ω * z) = ω ^ k * tlEval (transSq k) z :=
  qhom_norm (qhom_mod hω (qhom_transReduceAux hω (m := 0) (bhom_transED hω (k + 1))).1 (by omega)) z

end Azurite.DLMF
