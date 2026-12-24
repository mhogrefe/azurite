/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransCoeff
public import Azurite.Texts.DLMF.Chapter10.Section41U
public import Azurite.Texts.DLMF.Chapter10.Section20Zeta
public import Azurite.Texts.DLMF.Chapter9.Section7

@[expose] public section

/-!
# Debye's `U_k` as computable rational lists

`vzEval` evaluates a list of rational coefficients (lowest degree first) at a real point; sums,
scalings and products of lists (`tlAdd`, `tlScale`, `tlMul`) evaluate to sums, scalings and
products, `qDer` differentiates and `qInt` integrates from `0`. `uL k` is computed from
`U_{k+1}′ = ½(p²(1 − p²)U_k′)′ + ⅛(1 − 5p²)U_k`, `U_{k+1}(0) = 0`, and `debyeU k = vzEval (uL k)`.
-/

namespace Azurite.DLMF

/-- `∑ cᵢ xⁱ` for a list of rational coefficients. -/
noncomputable def vzEval : QPoly → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * vzEval p x

theorem vzEval_tlAdd (p q : QPoly) (x : ℝ) : vzEval (tlAdd p q) x = vzEval p x + vzEval q x := by
  induction p generalizing q with
  | nil => simp [tlAdd, vzEval]
  | cons a p ih =>
    cases q with
    | nil => simp [tlAdd, vzEval]
    | cons b q => simp only [tlAdd, vzEval, ih]; push_cast; ring

theorem vzEval_tlScale (c : ℚ) (p : QPoly) (x : ℝ) : vzEval (tlScale c p) x = c * vzEval p x := by
  induction p with
  | nil => simp [tlScale, vzEval]
  | cons a p ih =>
    simp only [tlScale, List.map_cons, vzEval] at ih ⊢
    rw [ih]; push_cast; ring

theorem vzEval_tlMul (p q : QPoly) (x : ℝ) : vzEval (tlMul p q) x = vzEval p x * vzEval q x := by
  induction p with
  | nil => simp [tlMul, vzEval]
  | cons a p ih =>
    simp only [tlMul, vzEval_tlAdd, vzEval_tlScale, vzEval, ih]; push_cast; ring

theorem continuous_qEval (p : QPoly) : Continuous (vzEval p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

theorem vzEval_zero (a : ℚ) (p : QPoly) : vzEval (a :: p) 0 = a := by simp [vzEval]

/-- The derivative of a list polynomial. -/
def qDer : QPoly → QPoly
  | [] => []
  | _ :: p => tlAdd p (0 :: qDer p)

theorem hasDerivAt_qEval (p : QPoly) (x : ℝ) : HasDerivAt (vzEval p) (vzEval (qDer p) x) x := by
  induction p with
  | nil => simpa [vzEval, qDer] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    have h := (hasDerivAt_const x (a : ℝ)).add ((hasDerivAt_id x).mul ih)
    refine h.congr_deriv ?_
    simp only [qDer, vzEval_tlAdd, vzEval, id]; push_cast; ring

/-- Auxiliary antiderivative: `x^{n+1}vzEval (qIntAux n p)` has derivative `xⁿ vzEval p`. -/
def qIntAux : ℕ → QPoly → QPoly
  | _, [] => []
  | n, a :: p => (a / (n + 1)) :: qIntAux (n + 1) p

theorem hasDerivAt_qIntAux (p : QPoly) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => x ^ (n + 1) * vzEval (qIntAux n p) x) (x ^ n * vzEval p x) x := by
  induction p generalizing n with
  | nil => simpa [qIntAux, vzEval] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    have h1 := (hasDerivAt_pow (n + 1) x).const_mul ((a : ℝ) / (n + 1))
    have h2 := ih (n + 1)
    refine (h1.add h2).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y => ?_)
    · simp only [vzEval]; push_cast; field_simp; ring
    · simp only [qIntAux, vzEval, Pi.add_apply]; push_cast; ring

/-- The antiderivative vanishing at `0`. -/
def qInt (p : QPoly) : QPoly := 0 :: qIntAux 0 p

theorem hasDerivAt_qInt (p : QPoly) (x : ℝ) : HasDerivAt (vzEval (qInt p)) (vzEval p x) x := by
  have h := hasDerivAt_qIntAux p 0 x
  simp only [zero_add, pow_one, pow_zero, one_mul] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp [qInt, vzEval]

theorem vzEval_qInt_zero (p : QPoly) : vzEval (qInt p) 0 = 0 := by simp [qInt, vzEval]

/-- **`U_k` as a rational list.** -/
def uL : ℕ → QPoly
  | 0 => [1]
  | k + 1 => qInt (tlAdd (tlScale (1 / 2) (qDer (tlMul [0, 0, 1, 0, -1] (qDer (uL k)))))
      (tlScale (1 / 8) (tlMul [1, 0, -5] (uL k))))

theorem vzEval_quartic (x : ℝ) : vzEval [0, 0, 1, 0, -1] x = x ^ 2 * (1 - x ^ 2) := by
  simp [vzEval]; ring

theorem vzEval_quad (x : ℝ) : vzEval [1, 0, -5] x = 1 - 5 * x ^ 2 := by
  simp [vzEval]; ring

theorem debyeU_eq_qEval (k : ℕ) : debyeU k = vzEval (uL k) := by
  induction k with
  | zero => funext x; simp [debyeU, uL, vzEval]
  | succ k ih =>
    have hd : deriv (debyeU k) = vzEval (qDer (uL k)) := by
      rw [ih]; funext x; exact (hasDerivAt_qEval _ x).deriv
    have hM : (fun q => q ^ 2 * (1 - q ^ 2) * deriv (debyeU k) q) =
        vzEval (tlMul [0, 0, 1, 0, -1] (qDer (uL k))) := by
      funext q; rw [hd, vzEval_tlMul, vzEval_quartic]
    set F : QPoly := tlAdd (tlScale (1 / 2) (qDer (tlMul [0, 0, 1, 0, -1] (qDer (uL k)))))
      (tlScale (1 / 8) (tlMul [1, 0, -5] (uL k)))
    have h1 : ∀ x, HasDerivAt (debyeU (k + 1)) (vzEval F x) x := fun x => by
      refine (hasDerivAt_debyeU_succ k x).congr_deriv ?_
      rw [hM, (hasDerivAt_qEval _ x).deriv, ih]
      simp only [F, vzEval_tlAdd, vzEval_tlScale, vzEval_tlMul, vzEval_quad]
      push_cast; ring
    have h2 : ∀ x, HasDerivAt (vzEval (uL (k + 1))) (vzEval F x) x := fun x => hasDerivAt_qInt F x
    have hc : ∀ x, HasDerivAt (fun x => debyeU (k + 1) x - vzEval (uL (k + 1)) x) 0 x := fun x =>
      ((h1 x).sub (h2 x)).congr_deriv (by ring)
    funext x
    have := is_const_of_deriv_eq_zero (fun x => (hc x).differentiableAt) (fun x => (hc x).deriv)
      x 0
    simp only [debyeU_zero_at] at this
    have h0 : vzEval (uL (k + 1)) 0 = 0 := vzEval_qInt_zero _
    linarith

/-! ### List utilities -/

theorem vzEval_append (p q : QPoly) (x : ℝ) :
    vzEval (p ++ q) x = vzEval p x + x ^ p.length * vzEval q x := by
  induction p with
  | nil => simp [vzEval]
  | cons a p ih => simp only [List.cons_append, vzEval, ih, List.length_cons, pow_succ]; ring

/-- Drop trailing zeros. -/
def qTrim : QPoly → QPoly
  | [] => []
  | a :: p => if qTrim p = [] ∧ a = 0 then [] else a :: qTrim p

theorem vzEval_qTrim (p : QPoly) (x : ℝ) : vzEval (qTrim p) x = vzEval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [qTrim]
    split_ifs with h
    · simp only [vzEval]; rw [← ih, h.1, h.2]; simp [vzEval]
    · rw [vzEval, vzEval, ih]

/-- **Reversal**: `x^{len p}·P(1/x) = P̃(x)` for a nonempty list. -/
theorem vzEval_reverse (a : ℚ) (p : QPoly) {x : ℝ} (hx : x ≠ 0) :
    x ^ p.length * vzEval (a :: p) x⁻¹ = vzEval (a :: p).reverse x := by
  induction p generalizing a with
  | nil => simp [vzEval]
  | cons b p ih =>
    rw [List.reverse_cons, vzEval_append, ← ih b, List.length_reverse]
    simp only [vzEval, List.length_cons]
    field_simp
    ring

theorem vzEval_take_drop (L : QPoly) (M : ℕ) (x : ℝ) :
    vzEval L x = vzEval (L.take M) x + x ^ (L.take M).length * vzEval (L.drop M) x := by
  conv_lhs => rw [← List.take_append_drop M L]
  rw [vzEval_append]

theorem vzEval_replicate_zero (M : ℕ) (x : ℝ) : vzEval (List.replicate M (0 : ℚ)) x = 0 := by
  induction M with
  | zero => rfl
  | succ M ih => simp [List.replicate_succ, vzEval, ih]

/-- If the first `M` coefficients vanish and the `M`-th is `κ`, then `L(x)/xᴹ → κ`. -/
theorem tendsto_qEval_div {L : QPoly} {M : ℕ} {κ : ℚ} (h1 : L.take M = List.replicate M (0 : ℚ))
    (h2 : L[M]? = some κ) :
    Filter.Tendsto (fun x => vzEval L x / x ^ M) (nhdsWithin 0 (Set.Ioi 0)) (nhds (κ : ℝ)) := by
  have hlen : M < L.length := by
    rcases Nat.lt_or_ge M L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h2; exact absurd h2 (by simp)
  have ht : (L.take M).length = M := by simp [List.length_take, Nat.min_eq_left hlen.le]
  obtain ⟨rest, hrest⟩ : ∃ rest, L.drop M = κ :: rest := by
    refine ⟨L.drop (M + 1), ?_⟩
    rw [List.drop_eq_getElem_cons hlen]
    congr 1
    rw [List.getElem?_eq_getElem hlen] at h2
    exact Option.some_injective _ h2
  have hc : Filter.Tendsto (vzEval (L.drop M)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (κ : ℝ)) := by
    have : Filter.Tendsto (vzEval (L.drop M)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (vzEval (L.drop M) 0)) :=
      ((continuous_qEval (L.drop M)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : vzEval (L.drop M) 0 = κ := by rw [hrest, vzEval_zero]
    rwa [h0] at this
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := (Set.mem_Ioi.1 hx).ne'
  rw [vzEval_take_drop L M x, h1, vzEval_replicate_zero, List.length_replicate]
  field_simp
  ring

/-! ### Rational Airy coefficients -/

def auQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => (6 * k + 1) * (6 * k + 3) * (6 * k + 5) / ((2 * k + 1) * 216 * (k + 1)) * auQ k

def avQ (k : ℕ) : ℚ := (6 * k + 1) / (1 - 6 * k) * auQ k

theorem airyU_eq_auQ (k : ℕ) : airyU k = auQ k := by
  induction k with
  | zero => simp [airyU, auQ]
  | succ k ih => rw [airyU, auQ, ih]; push_cast; ring

theorem airyV_eq_avQ (k : ℕ) : airyV k = avQ k := by
  rw [airyV, avQ, airyU_eq_auQ]; push_cast; ring

/-! ### The truncated `G` -/

/-- `G_N(r²) = ∑_{n≤N} r^{2n}/(2n+3)` as a list in `r`. -/
def vzG : ℕ → QPoly
  | 0 => [1 / 3]
  | N + 1 => vzG N ++ [0, (1 : ℚ) / (2 * ((N : ℚ) + 1) + 3)]

theorem vzG_length (N : ℕ) : (vzG N).length = 2 * N + 1 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [vzG, ih]; ring

theorem vzEval_gL (N : ℕ) (r : ℝ) :
    vzEval (vzG N) r = ∑ n ∈ Finset.range (N + 1), unifGC n * (r ^ 2) ^ n := by
  induction N with
  | zero => simp [vzG, vzEval, unifGC]
  | succ N ih =>
    rw [vzG, vzEval_append, ih, vzG_length, Finset.sum_range_succ _ (N + 1)]
    congr 1
    simp only [vzEval, unifGC]
    push_cast
    rw [← pow_mul]
    ring

theorem unifG_tail {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (N : ℕ) :
    0 ≤ unifG s - ∑ n ∈ Finset.range (N + 1), unifGC n * s ^ n ∧
      unifG s - ∑ n ∈ Finset.range (N + 1), unifGC n * s ^ n ≤ 2 * s ^ (N + 1) := by
  have habs : |s| < 1 := by rw [abs_of_nonneg hs0]; linarith
  have h := unifG_hasSum habs
  have ht := (hasSum_nat_add_iff' (N + 1)).2 h
  have hnn : ∀ n, 0 ≤ unifGC n * s ^ n := fun n => by unfold unifGC; positivity
  have hle : ∀ n, unifGC (n + (N + 1)) * s ^ (n + (N + 1)) ≤ s ^ (N + 1) * s ^ n := fun n => by
    have : unifGC (n + (N + 1)) ≤ 1 := by
      have := unifGC_le (n + (N + 1)); rwa [Real.norm_eq_abs, abs_of_pos (by unfold unifGC; positivity)] at this
    rw [pow_add, mul_comm (s ^ n)]
    exact mul_le_of_le_one_left (by positivity) this
  have hgeo : HasSum (fun n => s ^ (N + 1) * s ^ n) (s ^ (N + 1) * (1 - s)⁻¹) :=
    (hasSum_geometric_of_lt_one hs0 (by linarith)).mul_left _
  constructor
  · exact ht.nonneg fun n => hnn _
  · refine (hasSum_le hle ht hgeo).trans ?_
    have : (1 - s)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have := pow_nonneg hs0 (N + 1)
    nlinarith

/-! ### The lists for `A_k(0)`, `B_k(0)` -/

/-- `r^{3m}U_m(1/r)` as a list in `r`. -/
def uRev (m : ℕ) : QPoly := (qTrim (uL m)).reverse

def qPow (p : QPoly) : ℕ → QPoly
  | 0 => [1]
  | n + 1 => tlMul (qPow p n) p

theorem vzEval_qPow (p : QPoly) (n : ℕ) (x : ℝ) : vzEval (qPow p n) x = vzEval p x ^ n := by
  induction n with
  | zero => simp [qPow, vzEval]
  | succ n ih => rw [qPow, vzEval_tlMul, ih, pow_succ]

def qSum (f : ℕ → QPoly) : ℕ → QPoly
  | 0 => []
  | n + 1 => tlAdd (qSum f n) (f n)

theorem vzEval_qSum (f : ℕ → QPoly) (n : ℕ) (x : ℝ) :
    vzEval (qSum f n) x = ∑ j ∈ Finset.range n, vzEval (f j) x := by
  induction n with
  | zero => simp [qSum, vzEval]
  | succ n ih => rw [qSum, vzEval_tlAdd, ih, Finset.sum_range_succ]

/-- `∑_{j ≤ 2k} v_j G_N^{2k−j} r^{3(2k−j)}U_{2k−j}(1/r)`. -/
def vzKA (k N : ℕ) : QPoly :=
  qSum (fun j => tlScale (avQ j) (tlMul (qPow (vzG N) (2 * k - j)) (uRev (2 * k - j)))) (2 * k + 1)

/-- `∑_{j ≤ 2k+1} u_j G_N^{2k+1−j} r^{3(2k+1−j)}U_{2k+1−j}(1/r)`. -/
def vzKB (k N : ℕ) : QPoly :=
  qSum (fun j => tlScale (auQ j) (tlMul (qPow (vzG N) (2 * k + 1 - j)) (uRev (2 * k + 1 - j))))
    (2 * k + 2)

theorem uL_lengths : ∀ m ∈ List.range 8, (qTrim (uL m)).length = 3 * m + 1 := by decide +kernel

theorem vzKA_vals :
    (vzKA 0 0).take 0 = List.replicate 0 (0 : ℚ) ∧ (vzKA 0 0)[0]? = some (1 : ℚ) ∧
    (vzKA 1 3).take 6 = List.replicate 6 (0 : ℚ) ∧ (vzKA 1 3)[6]? = some ((-1 / 225 / 9 : ℚ)) ∧
    (vzKA 2 6).take 12 = List.replicate 12 (0 : ℚ) ∧ (vzKA 2 6)[12]? = some ((151439 / 218295000 / 81 : ℚ)) ∧
    (vzKA 3 9).take 18 = List.replicate 18 (0 : ℚ) ∧
      (vzKA 3 9)[18]? = some ((-887278009 / 2504935125000 / 729 : ℚ)) := by
  decide +kernel

theorem vzKB_vals :
    (vzKB 0 2).take 4 = List.replicate 4 (0 : ℚ) ∧ (vzKB 0 2)[4]? = some ((-(1 / 70) / 3 : ℚ)) ∧
    (vzKB 1 5).take 10 = List.replicate 10 (0 : ℚ) ∧ (vzKB 1 5)[10]? = some ((1213 / 1023750 / 27 : ℚ)) ∧
    (vzKB 2 8).take 16 = List.replicate 16 (0 : ℚ) ∧
      (vzKB 2 8)[16]? = some ((-(16542537833 / 37743205500000) / 243 : ℚ)) ∧
    (vzKB 3 11).take 22 = List.replicate 22 (0 : ℚ) ∧
      (vzKB 3 11)[22]? = some ((9597171184603 / 25476663712500000 / 2187 : ℚ)) := by
  decide +kernel

end Azurite.DLMF
