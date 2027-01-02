/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GlaisherKinkelin
public import Azurite.AzBigExpFloat.Equiv.PochhammerWidth
public import Azurite.AzBigExpFloat.Equiv.PolygammaWidth
public import Azurite.AzBigExpFloat.Equiv.EnclGeom
public import Azurite.Theory.Transcendental.GlaisherKinkelin

@[expose] public section

/-!
# Equivalence: the Glaisher–Kinkelin constant

`glaisherKinkelinPrecRound p mode` is the correct rounding of `DLMF.glaisherA = e^C`, the
Glaisher–Kinkelin constant (`ln A = C = 1/12 − ζ′(−1)`, `DLMF.deriv_zeta_neg_one`), or
`(nan, .eq)` when the fuel runs out (`glaisherKinkelinPrecRound_eq_or`);
`glaisherKinkelinPrecRoundFuel_zivSpec` adds completeness in the limit of the fuel.

The pieces: `hyperLow_llow` (the product `∏_{k<n} k^k`, `n = 2^m`, from products rounded down: `LLow`,
`mulLow_llow`, with the upper bound of `LLow.toEncl`), `hyperSum_aencl` (the terms, which envelop the
remainder: `glaisher_alt`, `altSumLoop_width`) and `hyperVal_mul_exp` (the identity
`A = (H / 2^e) exp v`).  They give `glaisherKinkelinParts_isEncl`, the enclosures at every level `w ≥ 64`, and
`glaisherKinkelinParts_lw`, `glaisherKinkelinParts_tw`, their widths in the calculus of
`Equiv/EnclGeom.lean`.  The Barnes `G`-function uses `glaisherKinkelinLnEnclWith_isEncl` and
`glaisherKinkelinLnEnclWith_tw`.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology Finset
open scoped Nat

/-! ### The products -/

/-- `f` is a positive lower bound of `F` within the factor `e^lam`. -/
def LLow (f : AzBigExpFloat) (F lam : ℝ) : Prop :=
  ∃ fv : ℝ, f.toVal = some (fv : EReal) ∧ 0 < fv ∧ fv ≤ F ∧ F ≤ fv * Real.exp lam

theorem LLow.mono {f : AzBigExpFloat} {F lam lam' : ℝ} (h : LLow f F lam) (hl : lam ≤ lam') :
    LLow f F lam' := by
  obtain ⟨fv, hf, h0, h1, h2⟩ := h
  exact ⟨fv, hf, h0, h1,
    h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) h0.le)⟩

theorem LLow.exact {f : AzBigExpFloat} {fv : ℝ} (hf : f.toVal = some (fv : EReal)) (h0 : 0 < fv) :
    LLow f fv 0 := ⟨fv, hf, h0, le_rfl, by simp⟩

/-- A product rounded down: three more units of `u`. -/
theorem LLow.mulFloor {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) {f g : AzBigExpFloat}
    {F G a b : ℝ} (hf : LLow f F a) (hg : LLow g G b) :
    LLow (mulPrecRound f g V .Floor).1 (F * G) (a + b + 3 * (1 / 2 : ℝ) ^ V) := by
  obtain ⟨fv, hfv, f0, f1, f2⟩ := hf
  obtain ⟨gv, hgv, g0, g1, g2⟩ := hg
  obtain ⟨r, hr, -, hr1, hr2⟩ := mulFloor_err hfv hgv V (mul_pos f0 g0).le
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = (1 / 2 : ℝ) ^ V := ⟨_, rfl⟩
  rw [← hud] at hu hr2 ⊢
  have hu0 : 0 < u := by rw [hud]; positivity
  have hx0 : 0 < fv * gv := mul_pos f0 g0
  have hrx : fv * gv * (1 - 2 * u) ≤ r := by linarith only [hr2]
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hx0 (by linarith only [hu])) hrx
  have hF0 : 0 < F := lt_of_lt_of_le f0 f1
  refine ⟨r, hr, hr0, hr1.trans (mul_le_mul f1 g1 g0.le hF0.le), ?_⟩
  have h3 : 1 + 3 * u ≤ Real.exp (3 * u) := by linarith only [Real.add_one_le_exp (3 * u)]
  have hx : fv * gv ≤ r * Real.exp (3 * u) := by
    have h4 : fv * gv * 1 ≤ fv * gv * ((1 - 2 * u) * (1 + 3 * u)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hx0.le
    have h5 : fv * gv * (1 - 2 * u) * (1 + 3 * u) ≤ r * Real.exp (3 * u) :=
      mul_le_mul hrx h3 (by linarith only [hu0]) hr0.le
    linarith only [h4, h5, show fv * gv * ((1 - 2 * u) * (1 + 3 * u))
      = fv * gv * (1 - 2 * u) * (1 + 3 * u) by ring]
  calc F * G ≤ fv * Real.exp a * (gv * Real.exp b) :=
        mul_le_mul f2 g2 (lt_of_lt_of_le g0 g1).le (mul_pos f0 (Real.exp_pos a)).le
    _ = fv * gv * (Real.exp a * Real.exp b) := by ring
    _ ≤ r * Real.exp (3 * u) * (Real.exp a * Real.exp b) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
    _ = r * Real.exp (a + b + 3 * u) := by
        rw [Real.exp_add, Real.exp_add]
        ring

/-- **The upper bound from the count of the roundings**: a lower bound within `e^lam`,
`lam ≤ K u ≤ 1/2`, and `glaisherUpper` enclose the number within `e^((2K + 4)u)`. -/
theorem LLow.toEncl {V : ℕ} [NeZero V] {f : AzBigExpFloat}
    {F lam : ℝ} (hf : LLow f F lam) {K : ℕ} (hK : lam ≤ K * (1 / 2 : ℝ) ^ V)
    (hK2 : (K : ℝ) * (1 / 2 : ℝ) ^ V ≤ 1 / 2) :
    LEncl (f, glaisherUpper V f K) F (2 * K * (1 / 2 : ℝ) ^ V + 4 * (1 / 2 : ℝ) ^ V) := by
  obtain ⟨fv, hfv, f0, f1, f2⟩ := hf
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = (1 / 2 : ℝ) ^ V := ⟨_, rfl⟩
  have hshift : (ofAzNat (AzNat.ofNat (2 * K)) <<< AzInt.ofInt (-(V : ℤ))).toVal
      = some ((2 * K * u : ℝ) : EReal) := by
    rw [toVal_shiftLeft_of_toVal (toVal_ofAzNat_ofNat (2 * K)), AzInt.toInt_ofInt, zpow_neg,
      zpow_natCast, hud, one_div, inv_pow]
    push_cast
    rfl
  rw [← hud] at hK hK2 ⊢
  have hu0 : 0 < u := by rw [hud]; positivity
  have hKu0 : 0 ≤ (K : ℝ) * u := by positivity
  obtain ⟨cv, hcv, hc1, hc2⟩ := addCeiling_abs toVal_one' hshift V
  rw [← hud, abs_of_pos (by linarith only [hKu0])] at hc2
  obtain ⟨hi, hhi, hh1, hh2⟩ := mulCeiling_abs hfv hcv V
  have hcv0 : 0 < cv := by linarith only [hc1, hKu0]
  rw [← hud, abs_of_pos (mul_pos f0 hcv0)] at hh2
  have hexp : Real.exp ((K : ℝ) * u) ≤ 1 + 2 * (K * u) := by
    rcases hKu0.eq_or_lt with h | h
    · rw [← h]; simp
    · have h2 := (Real.exp_bound_div_one_sub_of_interval' h (by linarith only [hK2])).le
      have h3 : 1 / (1 - (K : ℝ) * u) ≤ 1 + 2 * (K * u) := by
        rw [div_le_iff₀ (by linarith only [hK2])]
        nlinarith
      linarith only [h2, h3]
  refine ⟨fv, hi, hfv, hhi, f0, f1, ?_, ?_⟩
  · -- `F ≤ fv e^lam ≤ fv (1 + 2Ku) ≤ fv cv ≤ hi`
    have h1 : Real.exp lam ≤ cv :=
      (Real.exp_le_exp.mpr hK).trans (hexp.trans (by linarith only [hc1]))
    exact (f2.trans (mul_le_mul_of_nonneg_left h1 f0.le)).trans hh1
  · -- `hi ≤ fv (1 + 2Ku)(1 + 2u)²`
    have e1 : 1 + 2 * (K * u) ≤ Real.exp (2 * K * u) := by
      linarith only [Real.add_one_le_exp (2 * (K : ℝ) * u)]
    have e2 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith only [Real.add_one_le_exp (2 * u)]
    have hc3 : cv ≤ (1 + 2 * (K * u)) * (1 + 2 * u) := by linarith only [hc2]
    have hh3 : hi ≤ fv * cv * (1 + 2 * u) := by linarith only [hh2]
    have p1 : (0 : ℝ) < 1 + 2 * u := by linarith only [hu0]
    have p2 : (0 : ℝ) < 1 + 2 * (K * u) := by linarith only [hKu0]
    calc hi ≤ fv * cv * (1 + 2 * u) := hh3
      _ ≤ fv * ((1 + 2 * (K * u)) * (1 + 2 * u)) * (1 + 2 * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc3 f0.le) p1.le
      _ = fv * ((1 + 2 * (K * u)) * ((1 + 2 * u) * (1 + 2 * u))) := by ring
      _ ≤ fv * (Real.exp (2 * K * u) * (Real.exp (2 * u) * Real.exp (2 * u))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e1 (mul_le_mul e2 e2 p1.le (Real.exp_pos _).le)
            (mul_pos p1 p1).le (Real.exp_pos _).le) f0.le
      _ = fv * Real.exp (2 * K * u + 4 * u) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf

/-- `mulLow`: at most three more units of `u`. -/
theorem mulLow_llow {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) {f g : AzBigExpFloat} {F G a b : ℝ}
    (hf : LLow f F a) (hg : LLow g G b) : LLow (mulLow V f g) (F * G) (a + b + 3 * (1 / 2 : ℝ) ^ V) := by
  unfold mulLow
  split_ifs
  · obtain ⟨fv, hfv, f0, f1, f2⟩ := hf
    obtain ⟨gv, hgv, g0, g1, g2⟩ := hg
    have hu0 : (0 : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ V := by positivity
    refine ⟨fv * gv, ?_, mul_pos f0 g0, mul_le_mul f1 g1 g0.le (f0.le.trans f1), ?_⟩
    · rw [toVal_exactMul, hfv, hgv, Option.bind_some, Option.bind_some, Spec.mul_coe_coe]
    · calc F * G ≤ fv * Real.exp a * (gv * Real.exp b) := mul_le_mul f2 g2 (g0.le.trans g1) (mul_pos f0 (Real.exp_pos a)).le
        _ = fv * gv * Real.exp (a + b) := by rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_pos f0 g0).le
  · exact hf.mulFloor hu hg

/-- The entry `i` of the list is a lower bound of `f i` within `e^lam`. -/
def LLows : List AzBigExpFloat → (ℕ → ℝ) → ℝ → Prop
  | [], _, _ => True
  | x :: l, f, lam => LLow x (f 0) lam ∧ LLows l (fun i => f (i + 1)) lam

theorem prod_range_two_mul {M : Type*} [CommMonoid M] (F : ℕ → M) (N : ℕ) :
    ∏ i ∈ range (2 * N), F i = ∏ i ∈ range N, F (2 * i) * F (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih, prod_range_succ, mul_assoc]

theorem length_pairProds {α : Type} (mul : α → α → α) : ∀ (s : ℕ) (l : List α), l.length = 2 * s → (pairProds mul l).length = s
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | s + 1, [], h => by simp at h
  | s + 1, [_], h => by simp at h; omega
  | s + 1, x :: y :: l, h => by
    rw [pairProds, List.length_cons, length_pairProds mul s l (by simp only [List.length_cons] at h; omega)]

theorem length_oddEntries {α : Type} : ∀ (s : ℕ) (l : List α), l.length = 2 * s → (oddEntries l).length = s
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | s + 1, [], h => by simp at h
  | s + 1, [_], h => by simp at h; omega
  | s + 1, x :: y :: l, h => by
    rw [oddEntries, List.length_cons, length_oddEntries s l (by simp only [List.length_cons] at h; omega)]

theorem LLows.pairProds {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) : ∀ (s : ℕ) (l : List AzBigExpFloat) (f : ℕ → ℝ) (a : ℝ),
    l.length = 2 * s → LLows l f a → LLows (pairProds (mulLow V) l) (fun i => f (2 * i) * f (2 * i + 1)) (2 * a + 3 * (1 / 2 : ℝ) ^ V)
  | 0, [], _, _, _, _ => trivial
  | 0, _ :: _, _, _, h, _ => by simp at h
  | s + 1, [], _, _, h, _ => by simp at h
  | s + 1, [_], _, _, h, _ => by simp at h; omega
  | s + 1, x :: y :: l, f, a, h, hl => by
    obtain ⟨h1, h2, h3⟩ := hl
    refine ⟨(mulLow_llow hu h1 h2).mono (by linarith), ?_⟩
    exact LLows.pairProds hu s l (fun i => f (i + 1 + 1)) a (by simp only [List.length_cons] at h; omega) h3

theorem LLows.oddEntries : ∀ (s : ℕ) (l : List AzBigExpFloat) (f : ℕ → ℝ) (a : ℝ),
    l.length = 2 * s → LLows l f a → LLows (oddEntries l) (fun i => f (2 * i + 1)) a
  | 0, [], _, _, _, _ => trivial
  | 0, _ :: _, _, _, h, _ => by simp at h
  | s + 1, [], _, _, h, _ => by simp at h
  | s + 1, [_], _, _, h, _ => by simp at h; omega
  | s + 1, x :: y :: l, f, a, h, hl => by
    obtain ⟨-, h2, h3⟩ := hl
    exact ⟨h2, LLows.oddEntries s l (fun i => f (i + 1 + 1)) a (by simp only [List.length_cons] at h; omega) h3⟩

theorem prodTreeLow_llow {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) : ∀ (d : ℕ) (l : List AzBigExpFloat) (f : ℕ → ℝ) (a : ℝ),
    l.length = 2 ^ d → LLows l f a → LLow (prodTreeLow V d l) (∏ i ∈ range (2 ^ d), f i) (2 ^ d * a + 3 * 2 ^ d * (1 / 2 : ℝ) ^ V)
  | 0, [], _, _, h, _ => by simp at h
  | 0, x :: l, f, a, _, hl => by
    have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
    rw [prodTreeLow, List.headD_cons, pow_zero, prod_range_one]
    exact hl.1.mono (by linarith)
  | d + 1, l, f, a, h, hl => by
    have h2 : l.length = 2 * 2 ^ d := by rw [h]; ring
    have := prodTreeLow_llow hu d _ _ _ (length_pairProds _ _ l h2) (hl.pairProds hu _ l f a h2)
    rw [prodTreeLow, show 2 ^ (d + 1) = 2 * 2 ^ d by ring, prod_range_two_mul]
    exact this.mono (le_of_eq (by ring))

theorem prod_pow_self_two_mul (f : ℕ → ℝ) (N : ℕ) : ∏ i ∈ range (2 * N), f i ^ i =
    (∏ i ∈ range N, (f (2 * i) * f (2 * i + 1)) ^ i) * (∏ i ∈ range N, (f (2 * i) * f (2 * i + 1)) ^ i) * ∏ i ∈ range N, f (2 * i + 1) := by
  rw [prod_range_two_mul, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [pow_succ, mul_pow, pow_mul', pow_mul' (f (2 * i + 1))]; ring

theorem hyperTreeLow_llow {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) : ∀ (d : ℕ) (l : List AzBigExpFloat) (f : ℕ → ℝ) (a : ℝ),
    l.length = 2 ^ d → LLows l f a →
      LLow (hyperTreeLow V d l) (∏ i ∈ range (2 ^ d), f i ^ i) ((4 ^ d - 2 ^ d) / 2 * a + 6 * 4 ^ d * (1 / 2 : ℝ) ^ V)
  | 0, l, f, a, _, _ => by
    rw [hyperTreeLow, pow_zero, prod_range_one, pow_zero]
    exact (LLow.exact toVal_one' one_pos).mono (by norm_num)
  | d + 1, l, f, a, h, hl => by
    have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
    have h2 : l.length = 2 * 2 ^ d := by rw [h]; ring
    have h3 := hyperTreeLow_llow hu d _ _ _ (length_pairProds _ _ l h2) (hl.pairProds hu _ l f a h2)
    have h4 := prodTreeLow_llow hu d _ _ _ (length_oddEntries _ l h2) (hl.oddEntries _ l f a h2)
    rw [hyperTreeLow, show 2 ^ (d + 1) = 2 * 2 ^ d by ring, prod_pow_self_two_mul]
    refine (mulLow_llow hu (mulLow_llow hu h3 h3) h4).mono ?_
    have h5 : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    rw [pow_succ (4 : ℝ), pow_succ (2 : ℝ)]
    nlinarith

/-- The entry `i` of the list is `g i > 0`. -/
def NatEntries : List AzNat → (ℕ → ℕ) → Prop
  | [], _ => True
  | x :: l, g => (x.toNat = g 0 ∧ 0 < g 0) ∧ NatEntries l fun i => g (i + 1)

theorem NatEntries.llows : ∀ (l : List AzNat) (g : ℕ → ℕ), NatEntries l g → LLows (l.map ofAzNat) (fun i => (g i : ℝ)) 0
  | [], _, _ => trivial
  | x :: l, g, h => ⟨by
      have := LLow.exact (toVal_ofAzNat x) (by rw [h.1.1]; exact_mod_cast h.1.2)
      rwa [h.1.1] at this, NatEntries.llows l _ h.2⟩

theorem NatEntries.pairProds : ∀ (s : ℕ) (l : List AzNat) (g : ℕ → ℕ), l.length = 2 * s → NatEntries l g →
    NatEntries (pairProds (· * ·) l) fun i => g (2 * i) * g (2 * i + 1)
  | 0, [], _, _, _ => trivial
  | 0, _ :: _, _, h, _ => by simp at h
  | s + 1, [], _, h, _ => by simp at h
  | s + 1, [_], _, h, _ => by simp at h; omega
  | s + 1, x :: y :: l, g, h, hl => by
    obtain ⟨h1, h2, h3⟩ := hl
    exact ⟨⟨by rw [AzNat.toNat_mul, h1.1, h2.1], Nat.mul_pos h1.2 h2.2⟩,
      NatEntries.pairProds s l (fun i => g (i + 1 + 1)) (by simp only [List.length_cons] at h; omega) h3⟩

theorem NatEntries.oddEntries : ∀ (s : ℕ) (l : List AzNat) (g : ℕ → ℕ), l.length = 2 * s → NatEntries l g →
    NatEntries (oddEntries l) fun i => g (2 * i + 1)
  | 0, [], _, _, _ => trivial
  | 0, _ :: _, _, h, _ => by simp at h
  | s + 1, [], _, h, _ => by simp at h
  | s + 1, [_], _, h, _ => by simp at h; omega
  | s + 1, x :: y :: l, g, h, hl => by
    obtain ⟨-, h2, h3⟩ := hl
    exact ⟨h2, NatEntries.oddEntries s l (fun i => g (i + 1 + 1)) (by simp only [List.length_cons] at h; omega) h3⟩

theorem prodTreeNat_llow {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) : ∀ (d t : ℕ) (l : List AzNat) (g : ℕ → ℕ),
    l.length = 2 ^ d → NatEntries l g → LLow (prodTreeNat V d t l) (∏ i ∈ range (2 ^ d), (g i : ℝ)) (3 * 2 ^ d * (1 / 2 : ℝ) ^ V)
  | 0, t, l, g, h, hl => by
    rw [prodTreeNat]
    exact (prodTreeLow_llow hu 0 _ _ 0 (by rw [List.length_map, h]) hl.llows).mono (le_of_eq (by ring))
  | d + 1, 0, l, g, h, hl => by
    rw [prodTreeNat]
    exact (prodTreeLow_llow hu (d + 1) _ _ 0 (by rw [List.length_map, h]) hl.llows).mono (le_of_eq (by ring))
  | d + 1, t + 1, l, g, h, hl => by
    have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
    have h2 : l.length = 2 * 2 ^ d := by rw [h]; ring
    have := prodTreeNat_llow hu d t _ _ (length_pairProds _ _ l h2) (hl.pairProds _ l g h2)
    rw [prodTreeNat, show 2 ^ (d + 1) = 2 * 2 ^ d by ring, prod_range_two_mul]
    push_cast at this
    refine this.mono ?_
    rw [pow_succ (2 : ℝ)]
    have : (0 : ℝ) < 2 ^ d := by positivity
    nlinarith

theorem hyperTreeNat_llow {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) : ∀ (d t : ℕ) (l : List AzNat) (g : ℕ → ℕ),
    l.length = 2 ^ d → NatEntries l g → LLow (hyperTreeNat V d t l) (∏ i ∈ range (2 ^ d), (g i : ℝ) ^ i) (6 * 4 ^ d * (1 / 2 : ℝ) ^ V)
  | 0, t, l, g, _, _ => by
    rw [hyperTreeNat, pow_zero, prod_range_one, pow_zero]
    exact (LLow.exact toVal_one' one_pos).mono (by positivity)
  | d + 1, 0, l, g, h, hl => by
    rw [hyperTreeNat]
    exact (hyperTreeLow_llow hu (d + 1) _ _ 0 (by rw [List.length_map, h]) hl.llows).mono (le_of_eq (by ring))
  | d + 1, t + 1, l, g, h, hl => by
    have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
    have h2 : l.length = 2 * 2 ^ d := by rw [h]; ring
    have h3 := hyperTreeNat_llow hu d t _ _ (length_pairProds _ _ l h2) (hl.pairProds _ l g h2)
    have h4 := prodTreeNat_llow hu d (t + 1) _ _ (length_oddEntries _ l h2) (hl.oddEntries _ l g h2)
    push_cast at h3
    rw [hyperTreeNat, show 2 ^ (d + 1) = 2 * 2 ^ d by ring, prod_pow_self_two_mul fun i => (g i : ℝ)]
    refine (mulLow_llow hu (mulLow_llow hu h3 h3) h4).mono ?_
    have h5 : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    have h6 : (2 : ℝ) ^ d ≤ 4 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    rw [pow_succ (4 : ℝ)]
    nlinarith

theorem hyperList_spec : ∀ (k : ℕ) (l : List AzNat) (g : ℕ → ℕ), (∀ i < k, g i = max i 1) → NatEntries l (fun i => g (k + i)) →
    (hyperList k l).length = k + l.length ∧ NatEntries (hyperList k l) g
  | 0, l, g, _, hl => by simpa [hyperList] using hl
  | k + 1, l, g, hg, hl => by
    have h1 := hg k (by omega)
    obtain ⟨h2, h3⟩ := hyperList_spec k (AzNat.ofNat (max k 1) :: l) g (fun i hi => hg i (by omega))
      ⟨⟨by rw [AzNat.toNat_ofNat]; exact h1.symm, by show 0 < g k; rw [h1]; omega⟩, by
        have e : (fun i => g (k + (i + 1))) = fun i => g (k + 1 + i) := funext fun i => congrArg g (by ring)
        show NatEntries l fun i => g (k + (i + 1))
        rw [e]; exact hl⟩
    exact ⟨by rw [hyperList, h2, List.length_cons]; ring, h3⟩

/-- `∏_{k<2^m} k^k`. -/
noncomputable def hyperVal (m : ℕ) : ℝ := ∏ k ∈ range (2 ^ m), (k : ℝ) ^ k

/-- **The product**: a lower bound within `6n²` units, `n = 2^m`. -/
theorem hyperLow_llow {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) (m : ℕ) :
    LLow (hyperLow V m) (hyperVal m) (6 * 4 ^ m * (1 / 2 : ℝ) ^ V) := by
  obtain ⟨h1, h2⟩ := hyperList_spec (2 ^ m) [] (fun i => max i 1) (fun _ _ => rfl) trivial
  have h := hyperTreeNat_llow hu m (V / m).log2 _ _ (by rw [h1]; rfl) h2
  have e : ∏ i ∈ range (2 ^ m), ((max i 1 : ℕ) : ℝ) ^ i = hyperVal m := prod_congr rfl fun i _ => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [max_eq_left hi]
  rw [e] at h
  exact h

/-! ### The terms -/

/-- **A term on enclosures**: from an enclosure of `n^(−2k−2)`, the term `τ_k`, with `24 u`
more of relative width. -/
theorem glaisherTermEncl_lencl {V : ℕ} [NeZero V] (hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8) {n M k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkM : k ≤ M) {p : Encl} {lam : ℝ}
    (hp : LEncl p (1 / (n : ℝ) ^ (2 * (k + 1))) lam) :
    LEncl (glaisherTermEncl V (AzNat.tangentNumbers (M + 1)) (Encl.nat (n * n)) k p)
      (DLMF.glaisherTau n k) (lam + 24 * (1 / 2 : ℝ) ^ V) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := psiTermEncl_width hu (M := M + 1) (k := k + 1) (by omega) (by omega) hp
  have h2 := (h1.mul hu (LEncl.nat (n := n * n) (Nat.mul_pos hn hn))).div hu
    (LEncl.nat (n := 2 * k * (2 * k + 1)) (by positivity))
  unfold glaisherTermEncl
  have hval : psiCoeffT (k + 1) / (n : ℝ) ^ (2 * (k + 1)) * ((n * n : ℕ) : ℝ)
      / ((2 * k * (2 * k + 1) : ℕ) : ℝ) = DLMF.glaisherTau n k := by
    unfold DLMF.glaisherTau
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    push_cast
    field_simp
  rw [hval] at h2
  exact h2.mono (le_of_eq (by ring))

/-- A bound of the first term for every `n`. -/
theorem glaisherTau_one_le {n : ℕ} (hn : 1 ≤ n) : DLMF.glaisherTau n 1 ≤ 1024 := by
  have h := DLMF.glaisherTau_le_sixteen (n := 8) (k := 1) le_rfl (by norm_num)
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have h0 := psiCoeffT_pos (by norm_num : 1 ≤ 1 + 1)
  unfold DLMF.glaisherTau at h ⊢
  norm_num at h ⊢
  rw [div_le_iff₀ (by norm_num)] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **The terms envelop the remainder**: `glaisherSeq n − C` is the alternating partial sum
before the index `k` plus a remainder of the sign of the term `k`, bounded by it. -/
theorem glaisher_alt {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℝ, DLMF.glaisherSeq n - DLMF.glaisherC = altPartial (DLMF.glaisherTau n) k + r ∧
      0 ≤ (-1) ^ (k + 1) * r ∧ |r| ≤ DLMF.glaisherTau n k := by
  have hsum : ∀ k, 1 ≤ k →
      altPartial (DLMF.glaisherTau n) k = ∑ s ∈ Icc 2 k, DLMF.exTerm s n := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [altPartial]
    | succ k hk ih =>
      rw [altPartial_succ hk, ih, sum_Icc_succ_top (by omega), DLMF.exTerm_succ_eq_tau hn hk]
  obtain ⟨hs, -, -, habs⟩ := DLMF.dlmf_2_10_5_bound (m := k + 1) (by omega) hn
  refine ⟨DLMF.jlogR (k + 1) n, ?_, hs, ?_⟩
  · rw [hsum k hk]
    exact DLMF.glaisherSeq_sub_eq hn hk
  · rw [DLMF.exTerm_succ_eq_tau hn hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (DLMF.glaisherTau_pos hn hk)] at habs
    exact habs

theorem glaisherArg_ge (w : ℕ) : 24 ≤ glaisherArg w := by
  unfold glaisherArg glaisherTerms
  omega

theorem pb_glaisherArg : PB fun w : ℕ => ((glaisherArg w : ℕ) : ℝ) := by
  refine ((PB.natCast.const_mul 8).add (PB.const 24)).of_abs_le fun w => ?_
  have h : glaisherArg w ≤ 8 * w + 24 := by
    unfold glaisherArg glaisherTerms
    omega
  have h' : ((glaisherArg w : ℕ) : ℝ) ≤ 8 * (w : ℝ) + 24 := by exact_mod_cast h
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  exact h'

/-! ### The parameters -/

theorem hyperPrec_ge (w : ℕ) : w + 64 ≤ hyperPrec w := by unfold hyperPrec; omega

theorem one_le_hyperLog (w : ℕ) : 1 ≤ hyperLog w := by unfold hyperLog; split_ifs <;> omega

theorem hyperArg_bounds (w : ℕ) : 2 ^ hyperLog w ≤ 8 * w + 8 ∧ (64 ≤ w → 4 * hyperTerms w + 4 ≤ 2 ^ hyperLog w) := by
  have h1 : w < 2 ^ (w.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ w.log2 ≤ w + 1 := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp
    · exact (Nat.log2_self_le (by omega)).trans (by omega)
  unfold hyperLog hyperTerms
  split_ifs with h <;> rw [pow_add] at * <;> constructor <;> omega

/-- The table of the Barnes `G`-function is long enough for `ln A`. -/
theorem hyperTerms_le (w : ℕ) : hyperTerms w ≤ glaisherTerms w := by
  unfold hyperTerms glaisherTerms
  split_ifs <;> omega

theorem pb_hyperArg : PB fun w : ℕ => (2 : ℝ) ^ hyperLog w := by
  refine ((PB.natCast.const_mul 8).add (PB.const 8)).of_abs_le fun w => ?_
  have h' : (2 : ℝ) ^ hyperLog w ≤ 8 * (w : ℝ) + 8 := by exact_mod_cast (hyperArg_bounds w).1
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact h'

theorem hyperLog_le_arg (w : ℕ) : hyperLog w ≤ 2 ^ hyperLog w := Nat.lt_two_pow_self.le

theorem pb_hyperLog : PB fun w : ℕ => ((hyperLog w : ℕ) : ℝ) :=
  pb_hyperArg.of_abs_le fun w => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
    exact_mod_cast hyperLog_le_arg w

theorem pb_hyperPrec : PB fun w : ℕ => ((hyperPrec w : ℕ) : ℝ) := by
  have h := (PB.natCast.add (pb_hyperLog.const_mul 2)).add (PB.const 64)
  refine h.of_abs_le fun w => le_of_eq ?_
  unfold hyperPrec; push_cast; rfl

/-- `n² u = 2^(−w−64)`. -/
theorem hyperArg_sq_mul (w : ℕ) : ((2 : ℝ) ^ hyperLog w) ^ 2 * (1 / 2 : ℝ) ^ hyperPrec w = (1 / 2 : ℝ) ^ (w + 64) := by
  unfold hyperPrec
  rw [show w + 2 * hyperLog w + 64 = hyperLog w * 2 + (w + 64) by ring, pow_add, ← mul_assoc, ← pow_mul, ← mul_pow]
  norm_num

theorem hyperArg_sq_mul_le (w : ℕ) : ((2 : ℝ) ^ hyperLog w) ^ 2 * (1 / 2 : ℝ) ^ hyperPrec w ≤ 1 / 2 ^ 64 := by
  rw [hyperArg_sq_mul, ← one_div_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-! ### The sum -/

noncomputable def gkAN (N : ℝ) : ℝ :=
  N * (32 * (12 * N + 18) + 4 * (33 * N + 33)) + 2 * (33 * N + 33)

/-- **The width of `hyperSum`**: twice the last term, and the roundings. -/
noncomputable def hyperDelta (w : ℕ) : ℝ :=
  gkAN (2 ^ hyperLog w) * (1 / 2 : ℝ) ^ hyperPrec w + (1 / 2 : ℝ) ^ w + 2 * |DLMF.glaisherTerm (2 ^ hyperLog w) (hyperTerms w)|

/-- The terms decrease while `k + 1 ≤ n`. -/
theorem glaisherTau_succ_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : ((k + 1 : ℕ) : ℝ) ≤ n) :
    DLMF.glaisherTau n (k + 1) ≤ DLMF.glaisherTau n k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc := psiCoeffT_pos (k := k + 1) (by omega)
  have h1 := polyT_succ_le 0 (k := k + 1) (by omega) hn0 (by push_cast at h ⊢; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                                             linarith)
  simp only [polyT, Nat.ascFactorial_zero, Nat.cast_one, mul_one] at h1
  have e (j : ℕ) (hj : 1 ≤ j) : DLMF.glaisherTau n j = psiCoeffT (j + 1) / (n : ℝ) ^ (2 * (j + 1)) * ((n : ℝ) ^ 2 / (2 * j * (2 * j + 1))) := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    rw [DLMF.glaisherTau, show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
    field_simp
  rw [e k hk, e (k + 1) (by omega)]
  refine mul_le_mul h1 ?_ (by positivity) (div_pos hc (by positivity)).le
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  push_cast
  nlinarith

/-- **The sum**: `hyperSum` encloses `glaisherSeq n − C`, `n = 2^m`, on every table that is long enough. -/
theorem hyperSum_aencl {w : ℕ} (hw : 64 ≤ w) {M : ℕ} (hM : hyperTerms w ≤ M) :
    AEncl (hyperSum w (AzNat.tangentNumbers (M + 1))) (DLMF.glaisherSeq (2 ^ hyperLog w) - DLMF.glaisherC) (hyperDelta w) := by
  have hb := (hyperArg_bounds w).2 hw
  have hN2 := hyperArg_sq_mul_le w
  have hV64 := hyperPrec_ge w
  unfold hyperSum hyperDelta
  dsimp only
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ hyperLog w := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = hyperPrec w := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = hyperTerms w := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) := ⟨_, rfl⟩
  have hNn : (2 : ℝ) ^ hyperLog w = N := by rw [hN, hn]; push_cast; rfl
  rw [hNn, ← hV] at hN2
  rw [hNn]
  rw [← hn] at hb ⊢
  rw [← hV] at hV64 ⊢
  rw [← hj] at hb hM ⊢
  have hj1 : 1 ≤ j := by rw [hj]; unfold hyperTerms; omega
  have hn1 : 1 ≤ n := by omega
  have : NeZero V := ⟨by omega⟩
  have hu8 : (1 / 2 : ℝ) ^ V ≤ 1 / 8 := half_pow_le_eighth (by omega)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (1 / 2 : ℝ) ^ V := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast hn1
  have hN2u : N ^ 2 * u ≤ 1 / 288 := by rw [hu]; exact hN2.trans (by norm_num)
  have hjN : (j : ℝ) ≤ N := by rw [hN]; exact_mod_cast (show j ≤ n by omega)
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hNu : N * u ≤ 1 / 288 := (mul_le_mul_of_nonneg_right hNN hu0.le).trans hN2u
  have hu288 : u ≤ 1 / 288 := (le_mul_of_one_le_left hu0.le (one_le_pow₀ hN1)).trans hN2u
  obtain ⟨Lam, hLam⟩ : ∃ Lam : ℝ, Lam = (12 * (j : ℝ) + 18) * u := ⟨_, rfl⟩
  have hLamN : Lam ≤ (12 * N + 18) * u := by
    rw [hLam]
    exact mul_le_mul_of_nonneg_right (by linarith) hu0.le
  have hLam2 : Lam ≤ 1 / 2 := by linarith only [hLamN, hNu, hu288]
  have hinv2 : LEncl (Encl.div V (Encl.exact one) (Encl.nat (n * n))) (1 / N ^ 2)
      (0 + 0 + 6 * u) := by
    have := (LEncl.exact toVal_one' one_pos).div (w := V) hu8
      (LEncl.nat (n := n * n) (Nat.mul_pos hn1 hn1))
    rw [hu, hN]
    convert this using 2
    push_cast
    ring
  have hp1 : LEncl (Encl.div V (Encl.exact one) (Encl.nat (n * n * (n * n))))
      (1 / (n : ℝ) ^ (2 * (1 + 1))) (0 + 0 + 6 * u) := by
    have := (LEncl.exact toVal_one' one_pos).div (w := V) hu8
      (LEncl.nat (n := n * n * (n * n)) (Nat.mul_pos (Nat.mul_pos hn1 hn1) (Nat.mul_pos hn1 hn1)))
    rw [hu]
    convert this using 2
    push_cast
    ring
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hV64' : 64 ≤ V := by omega
  have hjV : j ≤ V := by
    rw [hj]; unfold hyperTerms; split_ifs <;> omega
  have hS := altSumLoop_width (V := V) (M := j) (t := DLMF.glaisherTau n)
    (q := fun k => 1 / (n : ℝ) ^ (2 * (k + 1)))
    (term := fun W => glaisherTermEncl W (AzNat.tangentNumbers (M + 1)) (Encl.nat (n * n)))
    (T := 16) (B := 33 * N + 33) (Lam := Lam) (c := 24)
    (μ := DLMF.glaisherSeq n - DLMF.glaisherC) (i2 := 1 / N ^ 2) hV64' hjV hinv2 (by positivity)
    (fun k _ => by
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring, pow_add, hN]
      field_simp)
    (toVal_lnGammaTol w) hLam2 (by norm_num) (by norm_num) (by norm_num)
    (fun k hk _ => DLMF.glaisherTau_pos hn1 hk)
    (fun k hk hkj => DLMF.glaisherTau_le_sixteen hk (by omega))
    (fun k hk hkj => glaisherTau_succ_le hn1 hk (by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hkj
      rw [← hN]; linarith only [h1, hjN]))
    (fun W k p lam hW hk hkj hp => by
      have : NeZero W := ⟨by rintro rfl; norm_num at hW⟩
      exact glaisherTermEncl_lencl hW hn1 hk (hkj.trans hM) hp)
    (fun k hk _ => glaisher_alt hn1 hk)
    (by rw [← hu]; linarith only [hNu, hu288])
    (by
      have h1 : (j : ℝ) * (16 + 2 * 16 * Lam + 1) ≤ j * 33 :=
        mul_le_mul_of_nonneg_left (by linarith only [hLam2]) (by linarith only [hj0])
      linarith only [h1, hjN])
    (j - 1) (V + 8) 1 _ (Encl.exact zero) (0 + 0 + 6 * u) 0 le_rfl (by omega)
    (SeriesState.first hp1 (by positivity) (DLMF.glaisherTau_le_sixteen le_rfl (by omega)))
    (by
      rw [← hu, hLam, Nat.cast_sub hj1]
      push_cast
      linarith)
    (by simpa [altPartial] using AEncl.exact toVal_zero') (by simp)
  rw [← hu] at hS ⊢
  have hτβ : DLMF.glaisherTau n j = |DLMF.glaisherTerm n j| := DLMF.glaisherTau_eq_abs hn1 hj1
  rw [hτβ] at hS
  refine hS.mono ?_
  have hj1' : (((j - 1 : ℕ) : ℕ) : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast (show j - 1 ≤ n by omega)
  have hLam0 : 0 ≤ Lam := by rw [hLam]; positivity
  have h3 : ((j - 1 : ℕ) : ℝ) * (2 * 16 * Lam + 4 * (33 * N + 33) * u)
      ≤ N * ((32 * (12 * N + 18) + 4 * (33 * N + 33)) * u) :=
    mul_le_mul hj1' (by linarith only [hLamN]) (by positivity) (by linarith only [hN1])
  have h4 : max ((1 / 2 : ℝ) ^ (w + 16)) (2 * |DLMF.glaisherTerm n j|) ≤ (1 / 2 : ℝ) ^ w + 2 * |DLMF.glaisherTerm n j| := by
    have h5 : (1 / 2 : ℝ) ^ (w + 16) ≤ (1 / 2 : ℝ) ^ w := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h6 : (0 : ℝ) < (1 / 2 : ℝ) ^ w := by positivity
    exact max_le (by linarith [abs_nonneg (DLMF.glaisherTerm n j)]) (by linarith)
  unfold gkAN
  linarith only [h3, h4]

theorem gs_hyperDelta : GS hyperDelta := by
  have hN := pb_hyperArg
  have h1 : PB fun w => gkAN (2 ^ hyperLog w) := by
    unfold gkAN
    exact (hN.mul ((((hN.const_mul 12).add (PB.const 18)).const_mul 32).add
      (((hN.const_mul 33).add (PB.const 33)).const_mul 4))).add
      (((hN.const_mul 33).add (PB.const 33)).const_mul 2)
  have h2 : GS fun w : ℕ => (1 / 2 : ℝ) ^ w :=
    GS.geom (e := fun w => w) (by norm_num) (by norm_num) le_rfl (Eventually.of_forall fun w => by omega)
  have h3 : GS fun w : ℕ => (1 / 4 : ℝ) ^ hyperTerms w :=
    GS.geom (by norm_num) (by norm_num) (c := 18) (by norm_num) (Eventually.of_forall fun w => by
      unfold hyperTerms; split_ifs <;> omega)
  have h4 : GS fun w : ℕ => 2 * |DLMF.glaisherTerm (2 ^ hyperLog w) (hyperTerms w)| := by
    refine ((GS.pb_mul ((hN.add (PB.const 1)).pow 2) h3).const_mul 32).of_le ?_
    filter_upwards [eventually_ge_atTop 64] with w hw
    have hb := (hyperArg_bounds w).2 hw
    have h5 := DLMF.abs_glaisherTerm_le (n := 2 ^ hyperLog w) (j := hyperTerms w) (by unfold hyperTerms; omega) hb
    have h6 : ((hyperTerms w : ℕ) : ℝ) ≤ 2 ^ hyperLog w := by exact_mod_cast (show hyperTerms w ≤ 2 ^ hyperLog w by omega)
    have h7 : ((hyperTerms w : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ hyperLog w + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h8 := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ hyperTerms w by positivity)
    rw [abs_of_nonneg (mul_nonneg zero_le_two (abs_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    linarith only [h5, h8]
  exact ((GS.pb_mul h1 (GS.half_pow hyperPrec_ge)).add h2).add h4

/-! ### The two parts -/

/-- The exponent `e` of the scaling of `H`. -/
def hyperExp (w : ℕ) : ℕ := (expOf (hyperLow (hyperPrec w) (hyperLog w))).abs.toNat - 1

/-- `H / 2^e`. -/
noncomputable def hyperScaled (w : ℕ) : ℝ := hyperVal (hyperLog w) / 2 ^ hyperExp w

/-- The coefficient of `(ln 2)/12`. -/
def hyperCoeff (w : ℕ) : ℕ := 6 * hyperLog w * (2 ^ hyperLog w * 2 ^ hyperLog w - 2 ^ hyperLog w) + hyperLog w - 12 * hyperExp w

/-- The exponent `v`. -/
noncomputable def hyperV (w : ℕ) : ℝ :=
  ((2 ^ hyperLog w * 2 ^ hyperLog w / 4 : ℕ) : ℝ) - (hyperCoeff w : ℝ) * Real.log 2 / (12 : ℕ) -
    (DLMF.glaisherSeq (2 ^ hyperLog w) - DLMF.glaisherC)

theorem hyperVal_pos (m : ℕ) : 0 < hyperVal m := prod_pos fun k _ => by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp
  · positivity

theorem one_le_hyperVal (m : ℕ) : 1 ≤ hyperVal m := by
  have h : ∀ n : ℕ, (1 : ℝ) ≤ ∏ k ∈ range n, (k : ℝ) ^ k := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ]
      refine one_le_mul_of_one_le_of_one_le ih ?_
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp
      · exact one_le_pow₀ (by exact_mod_cast h)
  exact h _

theorem log_hyperVal (m : ℕ) : Real.log (hyperVal m) = ∑ k ∈ (Icc 1 (2 ^ m) : Finset ℕ), (k : ℝ) * Real.log k - 2 ^ m * (m * Real.log 2) := by
  unfold hyperVal
  rw [Real.log_prod fun k _ => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · positivity]
  have h : ∀ n : ℕ, ∑ k ∈ range n, Real.log ((k : ℝ) ^ k) + n * Real.log n = ∑ k ∈ Icc 1 n, (k : ℝ) * Real.log k := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ← ih, sum_range_succ, Real.log_pow]
  rw [← h (2 ^ m)]
  push_cast
  rw [Real.log_pow]; ring

theorem log_hyperVal_le (m : ℕ) : Real.log (hyperVal m) ≤ m * Real.log 2 * ((2 ^ m * 2 ^ m - 2 ^ m) / 2) := by
  unfold hyperVal
  rw [Real.log_prod fun k _ => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · positivity]
  have hs : ∑ k ∈ range (2 ^ m), (k : ℝ) = (2 ^ m * 2 ^ m - 2 ^ m) / 2 := by
    have h : ∀ n : ℕ, ∑ k ∈ range n, (k : ℝ) = ((n : ℝ) * n - n) / 2 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [h]; push_cast; rfl
  rw [← hs, mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [Real.log_pow]
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp
  have h1 : Real.log k ≤ m * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (mem_range.mp hk).le)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k)

theorem four_le_hyperVal {m : ℕ} (hm : 2 ≤ m) : 4 ≤ hyperVal m := by
  have h : ∀ n : ℕ, 3 ≤ n → (4 : ℝ) ≤ ∏ k ∈ range n, (k : ℝ) ^ k := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => norm_num [prod_range_succ]
    | succ n hn ih =>
      rw [prod_range_succ]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
      nlinarith
  refine h _ ?_
  calc 3 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

/-- The facts of the scaling: `H / 2^e` in `[1, 4]`, `12 e ≤ 6m (n² − n) + m`, and its enclosure. -/
theorem hyper_scaling {w : ℕ} (hw : 2 ≤ hyperLog w) : 1 ≤ hyperScaled w ∧ hyperScaled w ≤ 4 ∧
    (hyperExp w : ℝ) ≤ hyperLog w * ((2 ^ hyperLog w * 2 ^ hyperLog w - 2 ^ hyperLog w) / 2) := by
  have hV := hyperPrec_ge w
  have : NeZero (hyperPrec w) := ⟨by omega⟩
  obtain ⟨fv, hf, f0, f1, f2⟩ := hyperLow_llow (V := hyperPrec w) (half_pow_le_eighth (by omega)) (hyperLog w)
  have hsq := hyperArg_sq_mul_le w
  have h4 : (4 : ℝ) ^ hyperLog w = (2 ^ hyperLog w) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hlam : 6 * 4 ^ hyperLog w * (1 / 2 : ℝ) ^ hyperPrec w ≤ 1 / 2 := by
    rw [h4]
    have : (1 : ℝ) / 2 ^ 64 ≤ 1 / 12 := by norm_num
    linarith
  have hexp : Real.exp (6 * 4 ^ hyperLog w * (1 / 2 : ℝ) ^ hyperPrec w) ≤ 2 := by
    refine (Real.exp_le_exp.mpr hlam).trans ?_
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  have hH := four_le_hyperVal hw
  have hf2 : hyperVal (hyperLog w) ≤ fv * 2 := f2.trans (mul_le_mul_of_nonneg_left hexp f0.le)
  have hfv2 : 2 ≤ fv := by linarith
  obtain ⟨b1, b2⟩ := abs_bounds_expOf hf f0.ne'
  rw [abs_of_pos f0] at b1 b2
  set E := (expOf (hyperLow (hyperPrec w) (hyperLog w))).toInt with hE
  have hE2 : 2 ≤ E := by
    by_contra hlt
    have h1 : (2 : ℝ) ^ E ≤ 2 ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_one] at h1; linarith
  have hEe : E - 1 = ((hyperExp w : ℕ) : ℤ) := by
    have h1 : ((expOf (hyperLow (hyperPrec w) (hyperLog w))).abs.toNat : ℤ) = |E| := by rw [hE, ← AzInt.toNat_abs, Int.natCast_natAbs]
    rw [abs_of_pos (by omega)] at h1
    unfold hyperExp; omega
  rw [hEe, zpow_natCast] at b1
  have b3 : fv < 2 * 2 ^ hyperExp w := by
    rw [show E = ((hyperExp w : ℕ) : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_natCast, zpow_one] at b2
    linarith
  have hp : (0 : ℝ) < 2 ^ hyperExp w := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold hyperScaled; rw [le_div_iff₀ hp]; linarith
  · unfold hyperScaled; rw [div_le_iff₀ hp]; linarith
  · have h1 := (Real.log_le_log hp (b1.trans f1)).trans (log_hyperVal_le _)
    rw [Real.log_pow] at h1
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine le_of_mul_le_mul_right ?_ hl
    linarith

/-- **The identity**: `(H / 2^e) exp v = A`. -/
theorem hyper_identity {w : ℕ} (hw : 2 ≤ hyperLog w) : Real.log (hyperScaled w) + hyperV w = DLMF.glaisherC := by
  obtain ⟨-, -, h3⟩ := hyper_scaling hw
  have hpos := hyperVal_pos (hyperLog w)
  have h4 : ((2 ^ hyperLog w * 2 ^ hyperLog w / 4 : ℕ) : ℝ) = 2 ^ hyperLog w * 2 ^ hyperLog w / 4 := by
    rw [Nat.cast_div (by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hw
      rw [hk, pow_add]; exact Dvd.intro _ (by ring : 4 * (2 ^ k * (2 ^ 2 * 2 ^ k)) = _)) (by norm_num)]
    push_cast; rfl
  have hle : 2 ^ hyperLog w ≤ 2 ^ hyperLog w * 2 ^ hyperLog w := Nat.le_mul_of_pos_left _ (by positivity)
  have h5 : (hyperCoeff w : ℝ) = 6 * hyperLog w * (2 ^ hyperLog w * 2 ^ hyperLog w - 2 ^ hyperLog w) + hyperLog w - 12 * hyperExp w := by
    unfold hyperCoeff
    rw [Nat.cast_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle]
    · push_cast; ring
    · have : ((12 * hyperExp w : ℕ) : ℝ) ≤ ((6 * hyperLog w * (2 ^ hyperLog w * 2 ^ hyperLog w - 2 ^ hyperLog w) + hyperLog w : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul (6 * _), Nat.cast_sub hle]
        push_cast
        have : (0 : ℝ) ≤ hyperLog w := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
  unfold hyperScaled hyperV DLMF.glaisherSeq
  rw [Real.log_div hpos.ne' (by positivity), log_hyperVal, Real.log_pow, h4, h5]
  push_cast
  rw [Real.log_pow]; ring

theorem hyper_mul_exp {w : ℕ} (hw : 2 ≤ hyperLog w) : hyperScaled w * Real.exp (hyperV w) = DLMF.glaisherA := by
  have h0 : 0 < hyperScaled w := lt_of_lt_of_le one_pos (hyper_scaling hw).1
  rw [DLMF.glaisherA, ← hyper_identity hw, Real.exp_add, Real.exp_log h0]

theorem hyperV_bounds {w : ℕ} (hw : 2 ≤ hyperLog w) : |hyperV w| ≤ |DLMF.glaisherC| + 2 := by
  obtain ⟨h1, h2, -⟩ := hyper_scaling hw
  have h3 := hyper_identity hw
  have h4 := Real.log_nonneg h1
  have h5 : Real.log (hyperScaled w) ≤ 2 := by
    refine (Real.log_le_log (by linarith) h2).trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  rw [show hyperV w = DLMF.glaisherC - Real.log (hyperScaled w) by linarith]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h4]; linarith

theorem two_le_hyperLog {w : ℕ} (hw : 2 ≤ w) : 2 ≤ hyperLog w := by
  have h1 : 1 ≤ w.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  unfold hyperLog; split_ifs <;> omega

theorem LEncl.shiftDown {a : Encl} {x lam : ℝ} (h : LEncl a x lam) (e : ℕ) : LEncl (Encl.shiftDown a e) (x / 2 ^ e) lam := by
  obtain ⟨l, u, hl, hu, p, a₁, b₁, c₁⟩ := h
  have e1 := toVal_shiftLeft_of_toVal hl (AzInt.ofInt (-(e : ℤ)))
  have e2 := toVal_shiftLeft_of_toVal hu (AzInt.ofInt (-(e : ℤ)))
  rw [AzInt.toInt_ofInt, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at e1 e2
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  refine ⟨l / 2 ^ e, u / 2 ^ e, e1, e2, div_pos p hp, div_le_div_of_nonneg_right a₁ hp.le, div_le_div_of_nonneg_right b₁ hp.le, ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right c₁ hp.le

/-- The first part. -/
theorem hyperFst_lencl (w : ℕ) (T : Array AzNat) :
    LEncl (glaisherKinkelinParts w T).1 (hyperScaled w) ((12 * (2 ^ hyperLog w) ^ 2 + 4) * (1 / 2 : ℝ) ^ hyperPrec w) := by
  have hV := hyperPrec_ge w
  have : NeZero (hyperPrec w) := ⟨by omega⟩
  have hsq := hyperArg_sq_mul_le w
  have h4 : (4 : ℝ) ^ hyperLog w = (2 ^ hyperLog w) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h := (hyperLow_llow (V := hyperPrec w) (half_pow_le_eighth (by omega)) (hyperLog w)).toEncl (V := hyperPrec w)
    (K := 6 * 2 ^ hyperLog w * 2 ^ hyperLog w) (le_of_eq (by rw [h4]; push_cast; ring)) (by
      push_cast
      have : (1 : ℝ) / 2 ^ 64 ≤ 1 / 12 := by norm_num
      linarith)
  exact (h.shiftDown (hyperExp w)).mono (le_of_eq (by push_cast; ring))

theorem ln2Bracket_lencl {V : ℕ} (hV : 2 ≤ V) : LEncl (ln2Bracket V) (Real.log 2) (40 * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨by omega⟩
  obtain ⟨l, h, hl, hh, h1, h2, h3, h4⟩ := ln2Bracket_spec V
  have h5 := h4 hV
  refine ⟨l, h, hl, hh, by linarith, h1, h2, ?_⟩
  have h6 := Real.add_one_le_exp (40 * (1 / 2 : ℝ) ^ V)
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ V := by positivity
  nlinarith

theorem hyperCoeff_pos {w : ℕ} (hw : 2 ≤ hyperLog w) : 0 < hyperCoeff w := by
  have h3 := (hyper_scaling hw).2.2
  have hle : 2 ^ hyperLog w ≤ 2 ^ hyperLog w * 2 ^ hyperLog w := Nat.le_mul_of_pos_left _ (by positivity)
  have : 12 * hyperExp w < 6 * hyperLog w * (2 ^ hyperLog w * 2 ^ hyperLog w - 2 ^ hyperLog w) + hyperLog w := by
    have : ((12 * hyperExp w : ℕ) : ℝ) < ((6 * hyperLog w * (2 ^ hyperLog w * 2 ^ hyperLog w - 2 ^ hyperLog w) + hyperLog w : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul (6 * _), Nat.cast_sub hle]
      push_cast
      have : (2 : ℝ) ≤ hyperLog w := by exact_mod_cast hw
      linarith
    exact_mod_cast this
  unfold hyperCoeff; omega

/-- The multiple of `ln 2`. -/
theorem hyperLn2_lencl {w : ℕ} (hw : 2 ≤ hyperLog w) :
    LEncl (Encl.div (hyperPrec w) (Encl.mul (hyperPrec w) (Encl.nat (hyperCoeff w)) (ln2Bracket (hyperPrec w))) (Encl.nat 12))
      ((hyperCoeff w : ℝ) * Real.log 2 / (12 : ℕ)) (52 * (1 / 2 : ℝ) ^ hyperPrec w) := by
  have hV := hyperPrec_ge w
  have : NeZero (hyperPrec w) := ⟨by omega⟩
  have hu := half_pow_le_eighth (W := hyperPrec w) (by omega)
  exact (((LEncl.nat (hyperCoeff_pos hw)).mul hu (ln2Bracket_lencl (by omega))).div hu (LEncl.nat (n := 12) (by norm_num))).mono (le_of_eq (by ring))

theorem eventually_hyper : ∀ᶠ w in atTop, 64 ≤ w ∧ 2 ≤ hyperLog w :=
  (eventually_ge_atTop 64).mono fun _ hw => ⟨hw, two_le_hyperLog (by omega)⟩

/-- **The second part**, at every level `w ≥ 64`. -/
theorem hyperSnd_isEncl {w : ℕ} (hw : 64 ≤ w) {M : ℕ} (hM : hyperTerms w ≤ M) :
    IsEncl (glaisherKinkelinParts w (AzNat.tangentNumbers (M + 1))).2 (hyperV w) := by
  have hV := hyperPrec_ge w
  have : NeZero (hyperPrec w) := ⟨by omega⟩
  exact ((AEncl.natEncl _).isEncl.sub (w := hyperPrec w) (hyperLn2_lencl (two_le_hyperLog (by omega))).isEnclPos.encloses0.encloses).sub
    (w := hyperPrec w) (hyperSum_aencl hw hM).isEncl

/-- **The width of the first part.** -/
theorem hyperFst_lw (T : ℕ → Array AzNat) : LW (fun w => (glaisherKinkelinParts w (T w)).1) hyperScaled :=
  ⟨_, GS.pb_mul (((pb_hyperArg.pow 2).const_mul 12).add (PB.const 4)) (GS.half_pow hyperPrec_ge),
    Eventually.of_forall fun w => ⟨by positivity, hyperFst_lencl w (T w)⟩⟩

/-- **The width of the second part.** -/
theorem hyperSnd_tw {M : ℕ → ℕ} (hM : ∀ w, hyperTerms w ≤ M w) :
    TW (fun w => (glaisherKinkelinParts w (AzNat.tangentNumbers (M w + 1))).2) hyperV := by
  have hN := pb_hyperArg
  have h1 : PB fun w : ℕ => ((2 ^ hyperLog w * 2 ^ hyperLog w / 4 : ℕ) : ℝ) :=
    (hN.mul hN).of_abs_le fun w => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.div_le_self (2 ^ hyperLog w * 2 ^ hyperLog w) 4
  have h2 : PB fun w : ℕ => (hyperCoeff w : ℝ) * Real.log 2 / (12 : ℕ) := by
    refine (((pb_hyperLog.const_mul 6).mul (hN.mul hN)).add pb_hyperLog).of_abs_le fun w => ?_
    have hc : hyperCoeff w ≤ 6 * hyperLog w * (2 ^ hyperLog w * 2 ^ hyperLog w) + hyperLog w :=
      (Nat.sub_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    have hc' : (hyperCoeff w : ℝ) ≤ 6 * hyperLog w * (2 ^ hyperLog w * 2 ^ hyperLog w) + hyperLog w := by exact_mod_cast hc
    have hl := Real.log_two_lt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc0 : (0 : ℝ) ≤ hyperCoeff w := Nat.cast_nonneg _
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    push_cast
    nlinarith
  have hL : LW (fun w => Encl.div (hyperPrec w) (Encl.mul (hyperPrec w) (Encl.nat (hyperCoeff w)) (ln2Bracket (hyperPrec w))) (Encl.nat 12))
      fun w => (hyperCoeff w : ℝ) * Real.log 2 / (12 : ℕ) :=
    ⟨_, (GS.half_pow hyperPrec_ge).const_mul 52, eventually_hyper.mono fun w hw => ⟨by positivity, hyperLn2_lencl hw.2⟩⟩
  have hS : TW (fun w => hyperSum w (AzNat.tangentNumbers (M w + 1))) fun w => DLMF.glaisherSeq (2 ^ hyperLog w) - DLMF.glaisherC := by
    refine ⟨?_, hyperDelta, gs_hyperDelta.tendsto, (eventually_ge_atTop 64).mono fun w hw => hyperSum_aencl hw (hM w)⟩
    refine (PB.const 1024).of_abs_le fun w => ?_
    have hn1 : 1 ≤ 2 ^ hyperLog w := Nat.one_le_two_pow
    obtain ⟨r, h1, -, h3⟩ := glaisher_alt hn1 (k := 1) le_rfl
    have h4 : altPartial (DLMF.glaisherTau (2 ^ hyperLog w)) 1 = 0 := by simp [altPartial]
    rw [h1, h4, zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1024)]
    exact h3.trans (glaisherTau_one_le hn1)
  exact TW.sub hyperPrec_ge (AW.sub hyperPrec_ge (AW.nat h1) (hL.toAW h2)).toTW hS

/-! ### `ln A`, for the Barnes `G`-function -/

/-- **The enclosure of `ln A`**, at every level `w ≥ 64`. -/
theorem glaisherKinkelinLnEnclWith_isEncl {w : ℕ} (hw : 64 ≤ w) {M : ℕ} (hM : hyperTerms w ≤ M) :
    IsEncl (glaisherKinkelinLnEnclWith w (AzNat.tangentNumbers (M + 1))) DLMF.glaisherC := by
  have hV := hyperPrec_ge w
  have : NeZero (hyperPrec w) := ⟨by omega⟩
  have h2 := two_le_hyperLog (w := w) (by omega)
  have h := (lnOfEncl_pos (w := hyperPrec w) (hyperFst_lencl w (AzNat.tangentNumbers (M + 1))).isEnclPos (by omega)).add (w := hyperPrec w) (hyperSnd_isEncl hw hM)
  rw [hyper_identity h2] at h
  exact h

/-- **The width of the enclosure of `ln A` tends to `0`.** -/
theorem glaisherKinkelinLnEnclWith_tw {M : ℕ → ℕ} (hM : ∀ w, hyperTerms w ≤ M w) :
    TW (fun w => glaisherKinkelinLnEnclWith w (AzNat.tangentNumbers (M w + 1))) fun _ => DLMF.glaisherC := by
  have hlog {w : ℕ} (hw : 2 ≤ hyperLog w) : |Real.log (hyperScaled w)| ≤ 2 * |DLMF.glaisherC| + 2 := by
    have h1 := hyper_identity hw
    have h2 := hyperV_bounds hw
    rw [show Real.log (hyperScaled w) = DLMF.glaisherC - hyperV w by linarith]
    exact (abs_sub _ _).trans (by linarith)
  have h1 := LW.ln hyperPrec_ge pb_hyperPrec (hyperFst_lw fun w => AzNat.tangentNumbers (M w + 1))
    (G := fun _ => 2 * |DLMF.glaisherC| + 2 + |Real.log (hyperScaled 0)| + |Real.log (hyperScaled 1)|) (PB.const _) fun w => by
      have a0 := abs_nonneg (Real.log (hyperScaled 0))
      have a1 := abs_nonneg (Real.log (hyperScaled 1))
      have a2 := abs_nonneg DLMF.glaisherC
      rcases Nat.lt_or_ge w 2 with h | h
      · interval_cases w <;> linarith
      · linarith [hlog (two_le_hyperLog h)]
  obtain ⟨-, ε, h3, h4⟩ := TW.add hyperPrec_ge h1.toTW (hyperSnd_tw hM)
  refine ⟨PB.const _, ε, h3, ?_⟩
  filter_upwards [h4, eventually_hyper] with w h5 h6
  rw [hyper_identity h6.2] at h5
  exact h5

/-! ### The constant -/

/-- **`glaisherKinkelinCore` answers with a positive enclosure of `A`.** -/
theorem glaisherKinkelinCore_spec {w : ℕ} (hw : 64 ≤ w) {neg : Bool} {b : Encl}
    (h : glaisherKinkelinCore w = some (neg, b)) :
    IsEnclPos b ((if neg then -1 else 1) * DLMF.glaisherA) := by
  have hV := hyperPrec_ge w
  have : NeZero (hyperPrec w) := ⟨by omega⟩
  unfold glaisherKinkelinCore at h
  obtain ⟨g, hg, hgeq⟩ := Option.map_eq_some_iff.mp h
  rw [Prod.mk.injEq] at hgeq
  obtain ⟨rfl, rfl⟩ := hgeq
  have h1 := gammaExpEncl_spec (hyperSnd_isEncl hw le_rfl) hw hg
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
  rw [one_mul, ← hyper_mul_exp (two_le_hyperLog (w := w) (by omega))]
  exact (hyperFst_lencl w _).isEnclPos.mul (by omega) h1

/-- **The core of `A` converges.** -/
theorem glaisherKinkelinCore_coreConv : CoreConv glaisherKinkelinCore DLMF.glaisherA := by
  obtain ⟨lam, hlam, hfst⟩ := hyperFst_lw fun w => AzNat.tangentNumbers (hyperTerms w + 1)
  obtain ⟨-, ε, hε, hsnd⟩ := hyperSnd_tw (M := hyperTerms) fun _ => le_rfl
  -- the relative width of the exponential
  set r : ℕ → ℝ := fun w => 80 * ((w : ℝ) + 9) * (1 / 2 : ℝ) ^ w + (24 * ε w + (1 / 2 : ℝ) ^ w / 4) with hr
  have hhalf : GS fun w : ℕ => (1 / 2 : ℝ) ^ w :=
    GS.geom (e := fun w => w) (by norm_num) (by norm_num) le_rfl (Eventually.of_forall fun w => by omega)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have h := (GS.pb_mul ((PB.natCast.add (PB.const 9)).const_mul 80) hhalf).tendsto.add ((hε.const_mul 24).add (hhalf.tendsto.div_const 4))
    rwa [show (0 : ℝ) + (24 * 0 + 0 / 4) = 0 by norm_num] at h
  have hreps (v : ℝ) (w : ℕ) : expOfBracketEps v (ε w) w = Real.exp v * r w := by
    simp only [hr, expOfBracketEps, expEps]; ring
  have hE : Tendsto (fun w => lam w + 2 * r w + 6 * (1 / 2 : ℝ) ^ hyperPrec w) atTop (𝓝 0) := by
    have h := (hlam.tendsto.add (hr0.const_mul 2)).add ((GS.half_pow hyperPrec_ge).const_mul 6).tendsto
    simpa using h
  have hE2 := hE.const_mul (2 * DLMF.glaisherA)
  rw [mul_zero] at hE2
  refine ⟨_, hE2, ?_⟩
  filter_upwards [hfst, hsnd, eventually_hyper, hr0.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num), hε.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hE.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with w h1 h2 h3 h4 h5 h6
  have hV := hyperPrec_ge w
  have : NeZero (hyperPrec w) := ⟨by omega⟩
  have hx := Real.exp_pos (hyperV w)
  have hε0 := h2.width_nonneg
  have hr1 : 0 ≤ r w := by simp only [hr]; positivity
  obtain ⟨b, hb, hb1, hb2⟩ := gammaExpEncl_width (neg := false) h2 h5 h3.1 (by
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hreps]; nlinarith)
  simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2
  rw [hreps] at hb2
  have hl := (LEncl.ofA hb2 (by nlinarith) hx).mono (lam' := 2 * r w) (le_of_eq (by field_simp))
  have hm := h1.2.mul (w := hyperPrec w) (half_pow_le_eighth (by omega)) hl
  rw [hyper_mul_exp h3.2] at hm
  refine ⟨false, Encl.mul (hyperPrec w) (glaisherKinkelinParts w (AzNat.tangentNumbers (hyperTerms w + 1))).1 b, ?_, ?_, ?_⟩
  · unfold glaisherKinkelinCore
    dsimp only
    rw [hb, Option.map_some]
  · simpa using hm.isEnclPos
  · simpa using (hm.toA (by have := h1.1; positivity) h6).toA

/-- **`glaisherKinkelinPrecRoundFuel` is a convergent loop.** -/
theorem glaisherKinkelinPrecRoundFuel_zivCases (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ZivCases (fun fuel => glaisherKinkelinPrecRoundFuel fuel p mode)
      (some ((DLMF.glaisherA : ℝ) : EReal)) p mode := by
  refine (ZivCases.of_core glaisherKinkelinCore_coreConv
    (fun w hw neg b hc => glaisherKinkelinCore_spec hw hc) p mode).congr fun fuel => ?_
  show glaisherKinkelinPrecRoundFuel fuel p mode = _
  unfold glaisherKinkelinPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  rfl

/-- **The specification of the Glaisher–Kinkelin constant** (`ZivSpec`): sound at every fuel,
and complete in the limit of the fuel at every precision at which `A` is no rounding
boundary.  The sets of arguments with a known value are empty: whether `A` is rational is not
known. -/
theorem glaisherKinkelinPrecRoundFuel_zivSpec :
    ZivSpec (fun _ : Unit => some ((DLMF.glaisherA : ℝ) : EReal))
      (fun fuel _ p mode => glaisherKinkelinPrecRoundFuel fuel p mode) ∅ ∅ where
  sound := fun fuel _ p _ mode => (glaisherKinkelinPrecRoundFuel_zivCases p mode).sound fuel
  complete := fun _ p _ mode hB => (glaisherKinkelinPrecRoundFuel_zivCases p mode).complete hB
  dyadic := fun _ h => absurd h (Set.notMem_empty _)
  nondyadic := fun _ h => absurd h (Set.notMem_empty _)
  correct := fun _ h => by
    rcases h with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **The Glaisher–Kinkelin constant is correctly rounded, or the fuel ran out**, at every
fuel. -/
theorem glaisherKinkelinPrecRoundFuel_eq_or (fuel p : ℕ) [NeZero p] (mode : RoundingMode) :
    glaisherKinkelinPrecRoundFuel fuel p mode
        = roundVal p mode (some ((DLMF.glaisherA : ℝ) : EReal)) ∨
      glaisherKinkelinPrecRoundFuel fuel p mode = (nan, .eq) :=
  (glaisherKinkelinPrecRoundFuel_zivCases p mode).sound fuel

/-- **The Glaisher–Kinkelin constant is correctly rounded, or the fuel ran out.** -/
theorem glaisherKinkelinPrecRound_eq_or (p : ℕ) [NeZero p] (mode : RoundingMode) :
    glaisherKinkelinPrecRound p mode
        = roundVal p mode (some ((DLMF.glaisherA : ℝ) : EReal)) ∨
      glaisherKinkelinPrecRound p mode = (nan, .eq) :=
  glaisherKinkelinPrecRoundFuel_eq_or (gammaFuel p) p mode

end Azurite.AzBigExpFloat
