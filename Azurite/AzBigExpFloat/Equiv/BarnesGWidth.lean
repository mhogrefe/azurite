/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.BarnesGBracket
public import Azurite.AzBigExpFloat.Equiv.EnclGeom

@[expose] public section

/-!
# The bracket of the Barnes `G`-function converges

`barnesGCoreOf_coreConv`: at an argument `x` (`BarnesArg`) that is no zero of `G`, the core
answers at every large level with a positive enclosure of `± G(x)` whose width tends to `0`.
The widths are kept by the calculus of `Equiv/EnclGeom.lean` (`AW`, `LW`, `TW`).  The pieces with
their own arguments are the product (`barnesProd_spec`) and the two alternating sums
(`altTable_aw`, from `altSumLoop_width`, on the list `barnesQList_lencl` of the terms).  At a fixed
argument the reflection is used at small levels only, so that the convergence concerns
`barnesDirEncl`.
-/

namespace Azurite.AzBigExpFloat

open Finset Filter Topology DLMF
open scoped Nat

/-! ### The products -/

/-- The distance of a real number off the zeros of `G` to them. -/
theorem exists_pos_le_abs_add {xv : ℝ} (hnz : ∀ m : ℕ, xv ≠ -m) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ j : ℕ, d ≤ |xv + j| := by
  by_cases hint : ∃ z : ℤ, xv = z
  · obtain ⟨z, rfl⟩ := hint
    refine ⟨1, one_pos, le_rfl, fun j => ?_⟩
    have hne : z + (j : ℤ) ≠ 0 := fun h => hnz j (by
      have : (z : ℝ) + j = 0 := by exact_mod_cast h
      linarith)
    have : (1 : ℤ) ≤ |z + (j : ℤ)| := Int.one_le_abs hne
    exact_mod_cast this
  · have hpos : 0 < |xv - round xv| := abs_pos.mpr fun h => hint ⟨round xv, by linarith⟩
    refine ⟨min 1 |xv - round xv|, lt_min one_pos hpos, min_le_left _ _, fun j => ?_⟩
    have := round_le xv (-(j : ℤ))
    push_cast at this
    rw [sub_neg_eq_add] at this
    exact (min_le_right _ _).trans this

/-- `|ln t| ≤ t + 1/t`. -/
theorem abs_log_le_add_inv {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ t + 1 / t := by
  have h1 := Real.log_le_sub_one_of_pos ht
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht)
  rw [one_div, Real.log_inv] at h2
  have h3 : 0 < 1 / t := one_div_pos.mpr ht
  rw [abs_le]
  constructor <;> linarith [one_div t]

/-- The size of the logarithm of the product. -/
theorem abs_log_barnesProd_le {xv d : ℝ} (hd0 : 0 < d) (hd : ∀ j : ℕ, d ≤ |xv + j|) (N : ℕ) :
    |Real.log (∏ j ∈ range N, |xv + j| ^ (j + 1))|
      ≤ (N : ℝ) ^ 2 * (|xv| + N + 1 / d) := by
  have hpos : ∀ j : ℕ, 0 < |xv + j| := fun j => lt_of_lt_of_le hd0 (hd j)
  rw [Real.log_prod (fun j _ => (pow_pos (hpos j) _).ne')]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : 0 ≤ |xv| + N + 1 / d := by positivity
  calc ∑ j ∈ range N, |Real.log (|xv + j| ^ (j + 1))|
      ≤ ∑ _j ∈ range N, (N : ℝ) * (|xv| + N + 1 / d) := by
        refine sum_le_sum fun j hj => ?_
        have hjN : j + 1 ≤ N := mem_range.mp hj
        have hjN' : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hjN
        rw [Real.log_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 := abs_log_le_add_inv (hpos j)
        have h2 : |xv + j| ≤ |xv| + N := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
          have : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
          linarith
        have h3 : 1 / |xv + j| ≤ 1 / d := one_div_le_one_div_of_le hd0 (hd j)
        exact mul_le_mul hjN' (by linarith) (abs_nonneg _) hN0
    _ = (N : ℝ) ^ 2 * (|xv| + N + 1 / d) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-! ### The levels -/

theorem pb_bgTerms (A : BarnesPt) : PB fun w : ℕ => ((bgTerms A w : ℕ) : ℝ) := by
  refine (PB.natCast.add (PB.const 3)).of_abs_le fun w => ?_
  have h' : ((bgTerms A w : ℕ) : ℝ) ≤ (w : ℝ) + 3 := by exact_mod_cast (bgTerms_facts A w).2.1
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  exact h'

theorem pb_bgArg (A : BarnesPt) : PB fun w : ℕ => ((bgArg A w : ℕ) : ℝ) := by
  refine ((PB.natCast.const_mul 8).add (PB.const 24)).of_abs_le fun w => ?_
  have h' : ((bgArg A w : ℕ) : ℝ) ≤ 8 * (w : ℝ) + 24 := by exact_mod_cast (bgTerms_facts A w).2.2.2.2.2
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  exact h'

theorem pb_bgN {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) :
    PB fun w : ℕ => ((bgN A w : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := hA.shift_le
  refine ((pb_bgArg A).add (PB.const |C|)).of_abs_le fun w => ?_
  have h := hC (bgArg A w)
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  exact h.trans (by linarith [le_abs_self C])

theorem pb_bgV {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) :
    PB fun w : ℕ => ((bgV A w : ℕ) : ℝ) := by
  refine ((PB.natCast.add (((PB.const (A.eb : ℝ)).add
    (((pb_bgN hA).add (pb_bgArg A)).add (PB.const 4))).const_mul 3)).add
    (PB.const 64)).of_abs_le fun w => ?_
  have h1 := log2_le_self (bgN A w + bgArg A w + 3)
  have h : bgV A w ≤ w + 3 * (A.eb + (bgN A w + bgArg A w + 4)) + 64 := by
    unfold bgV bgE
    have := max_le_add_of_nonneg (Nat.zero_le A.eb)
      (Nat.zero_le ((bgN A w + bgArg A w + 3).log2 + 1))
    omega
  have h' : ((bgV A w : ℕ) : ℝ) ≤ (w : ℝ) + 3 * ((A.eb : ℝ)
      + ((bgN A w : ℝ) + bgArg A w + 4)) + 64 := by exact_mod_cast h
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  exact h'

/-- The argument at level `w`: an enclosure of geometrically small width. -/
theorem bgX_aw {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) :
    AW (fun w => A.X (bgV A w)) fun _ => xv :=
  ⟨PB.const xv, fun w => (1 / 2 : ℝ) ^ bgV A w, GS.half_pow (bgV_ge A),
    Eventually.of_forall fun w => hA.encl _ (by have := bgV_ge A w; omega)⟩

/-- The argument `y = x + N − 1` is beyond `24`. -/
theorem bgy_gt {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (w : ℕ) :
    8 * (bgTerms A w : ℝ) < xv + bgN A w - 1 ∧ 24 < xv + bgN A w - 1 := by
  have h1 := bgY_gt hA w
  have h2 : (3 : ℝ) ≤ bgTerms A w := by exact_mod_cast (bgTerms_facts A w).1
  constructor <;> linarith

/-- The enclosure of `y`. -/
def bgy (A : BarnesPt) (w : ℕ) : Encl :=
  Encl.sub (bgV A w) (Encl.add (bgV A w) (A.X (bgV A w)) (Encl.nat (bgN A w))) (Encl.exact one)

theorem bgy_aw {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) :
    AW (bgy A) fun w => xv + bgN A w - 1 :=
  AW.sub (bgV_ge A) (AW.add (bgV_ge A) (bgX_aw hA) (AW.nat (pb_bgN hA))) (AW.exact toVal_one')

theorem bgy_lw {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) :
    LW (bgy A) fun w => xv + bgN A w - 1 :=
  (bgy_aw hA).toLW (Eventually.of_forall fun w => by linarith [(bgy_gt hA w).2])

/-! ### The alternating sums -/

/-- `max` of two geometrically small sequences. -/
theorem GS.max {f g : ℕ → ℝ} (hf : GS f) (hg : GS g) : GS fun w => max (f w) (g w) := by
  obtain ⟨P, ρ, hP, h0, h1, hev⟩ := hf
  obtain ⟨Q, σ, hQ, k0, k1, kev⟩ := hg
  refine ⟨fun w => |P w| + |Q w|, Max.max ρ σ, hP.abs.add hQ.abs, le_max_of_le_left h0,
    max_lt h1 k1, ?_⟩
  filter_upwards [hev, kev] with w a b
  have e1 : P w * ρ ^ w ≤ |P w| * Max.max ρ σ ^ w :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg h0 w)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (le_max_left _ _) w) (abs_nonneg _))
  have e2 : Q w * σ ^ w ≤ |Q w| * Max.max ρ σ ^ w :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg k0 w)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k0 (le_max_right _ _) w) (abs_nonneg _))
  have : |Max.max (f w) (g w)| ≤ |f w| + |g w| := by
    rcases max_cases (f w) (g w) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [abs_nonneg (f w), abs_nonneg (g w)]
  calc |Max.max (f w) (g w)| ≤ |f w| + |g w| := this
    _ ≤ |P w| * Max.max ρ σ ^ w + |Q w| * Max.max ρ σ ^ w := by linarith
    _ = _ := by ring

/-- **An alternating sum on a table of terms**: terms at most `16`, each with a relative width `l` whose product with the term
is geometrically small, enveloping `μ`, the last one geometrically small. -/
theorem altTable_aw {V M wt : ℕ → ℕ} {term : ℕ → ℕ → Encl} {t : ℕ → ℕ → ℝ} {μ lam : ℕ → ℝ} (hV : ∀ w, w + 64 ≤ V w) (hwt : ∀ w, w ≤ wt w)
    (pbM : PB fun w => ((M w : ℕ) : ℝ)) (hM1 : ∀ w, 1 ≤ M w) (glam : GS lam)
    (hterm : ∀ᶠ w in atTop, 0 ≤ lam w ∧ ∀ k, 1 ≤ k → k ≤ M w → ∃ l, LEncl (term w k) (t w k) l ∧ 0 ≤ l ∧ l ≤ 2 / 3 ∧ t w k * l ≤ 16 * lam w)
    (hpos : ∀ w k, 1 ≤ k → 0 < t w k) (h16 : ∀ w k, 1 ≤ k → k ≤ M w → t w k ≤ 16)
    (hμ : ∀ w k, 1 ≤ k → ∃ r : ℝ, μ w = altPartial (t w) k + r ∧ 0 ≤ (-1) ^ (k + 1) * r ∧ |r| ≤ t w k) (glast : GS fun w => 2 * t w (M w)) :
    AW (fun w => altTableLoop (V w) (term w) (powerOf2 (-(AzNat.ofNat (wt w + 16)).toAzInt)) (M w - 1) 1 (Encl.exact zero)) μ := by
  have gu : GS fun w => (1 / 2 : ℝ) ^ V w := GS.half_pow hV
  have pbJ1 : PB fun w : ℕ => ((M w - 1 : ℕ) : ℝ) :=
    pbM.of_abs_le fun w => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sub_le _ _
  have gBu : GS fun w => 4 * (33 * ((M w : ℕ) : ℝ) + 33) * (1 / 2 : ℝ) ^ V w :=
    GS.pb_mul (((pbM.const_mul 33).add (PB.const 33)).const_mul 4) gu
  have gtol : GS fun w : ℕ => (1 / 2 : ℝ) ^ (wt w + 16) :=
    GS.geom (by norm_num) (by norm_num) le_rfl (Eventually.of_forall fun w => by have := hwt w; omega)
  refine ⟨(PB.const 16).of_abs_le fun w => ?_, fun w => 0 + ((M w - 1 : ℕ) : ℝ)
      * (2 * 16 * lam w + 4 * (33 * ((M w : ℕ) : ℝ) + 33) * (1 / 2 : ℝ) ^ V w)
      + max ((1 / 2 : ℝ) ^ (wt w + 16)) (2 * t w (M w))
      + 2 * (33 * ((M w : ℕ) : ℝ) + 33) * (1 / 2 : ℝ) ^ V w, ?_, ?_⟩
  · obtain ⟨r, h1, -, h3⟩ := hμ w 1 le_rfl
    rw [altPartial_one, zero_add] at h1
    rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact h3.trans (h16 w 1 le_rfl (hM1 w))
  · exact (((GS.zero.add (GS.pb_mul pbJ1 ((glam.const_mul (2 * 16)).add gBu))).add
      (gtol.max glast)).add (GS.pb_mul (((pbM.const_mul 33).add (PB.const 33)).const_mul 2) gu))
  · filter_upwards [hterm, glam.eventually_le (by norm_num : (0 : ℝ) < 1 / 2), gBu.eventually_le one_pos] with w ht hL hB
    have hVw := hV w
    have : NeZero (V w) := ⟨by omega⟩
    have hL' := (le_abs_self _).trans hL
    have hjr : (0 : ℝ) ≤ ((M w : ℕ) : ℝ) := Nat.cast_nonneg _
    have hM := hM1 w
    exact altTableLoop_width (V := V w) (M := M w) (t := t w) (term := term w)
      (T := 16) (B := 33 * ((M w : ℕ) : ℝ) + 33) (Lam := lam w) (μ := μ w) (toVal_lnGammaTol (wt w)) ht.1 hL' (by norm_num)
      (fun k hk _ => hpos w k hk) (fun k hk hkM => h16 w k hk hkM) ht.2 (fun k hk _ => hμ w k hk) ((le_abs_self _).trans hB) (by nlinarith)
      (M w - 1) 1 (Encl.exact zero) 0 le_rfl (by omega)
      (by rw [altPartial_one]; exact ⟨0, 0, toVal_zero', toVal_zero', le_rfl, le_rfl, by simp⟩)
      (by simp)

/-- The list of the terms: the invariant of the sum (`SeriesState`) goes from one to the next. -/
theorem barnesQList_lencl {V : ℕ} (hV : 64 ≤ V) {M : ℕ} (hMV : M ≤ V) {inv2 : Encl} {y l2 T : ℝ} (hy : 0 < y) (hky : (M : ℝ) ≤ 27 / 10 * y)
    (hl2 : 0 ≤ l2) (hT : 1 ≤ T) (hterm : ∀ k, 1 ≤ k → k ≤ M → stirlingQ y k ≤ T) (hi : LEncl inv2 (1 / y ^ 2) l2) (z : Encl) :
    ∀ (f W k : ℕ) (p : Encl) (ξ : ℝ), 1 ≤ k → k + f ≤ M + 1 → SeriesState V (stirlingQ y) (fun k => 1 / y ^ (2 * k - 1)) T k W p ξ → ∀ i < f,
      ∃ l, LEncl ((barnesQList V (AzNat.tangentNumbers M) inv2 f W k p).getD i z) (stirlingQ y (k + i)) l ∧ 0 ≤ l ∧
        l ≤ ξ + i * (l2 + 6 * (1 / 2 : ℝ) ^ V) + 1 / 1000 ∧ stirlingQ y (k + i) * l ≤ T * (ξ + i * (l2 + 6 * (1 / 2 : ℝ) ^ V) + 12 * (1 / 2 : ℝ) ^ V)
  | 0, _, _, _, _, _, _, _, i, hif => absurd hif (Nat.not_lt_zero i)
  | f + 1, W, k, p, ξ, hk, hkf, hs, i, hif => by
    have hterml := hs.term_lencl hV hMV (by omega : k ≤ M) (by linarith) (c := 12) (by norm_num) (by norm_num)
      (term := fun W => stirlingTermEncl W (AzNat.tangentNumbers M)) (fun W k p lam hW hk hkM hp => by
        have : NeZero W := ⟨by rintro rfl; norm_num at hW⟩
        exact stirlingTermEncl_width hW hk hkM hp) hk
    obtain ⟨l, h1, h2, h3, h4⟩ := hterml
    rw [barnesQList]
    cases i with
    | zero =>
      rw [List.getD_cons_zero, add_zero]
      exact ⟨l, h1, h2, by simpa using h3, by simpa using h4⟩
    | succ i =>
      rw [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by ring]
      obtain ⟨a, b, -, hb, -, -, hb1, -⟩ := h1
      have hs' := hs.next hV hk hT (hterm k hk (by omega)) (stirlingTerm_succ_le hk hy (le_trans (by exact_mod_cast (by omega : k ≤ M)) hky))
        hi hl2 (by
          show 1 / y ^ (2 * (k + 1) - 1) = 1 / y ^ (2 * k - 1) * (1 / y ^ 2)
          rw [show 2 * (k + 1) - 1 = 2 * k - 1 + 2 by omega, pow_add]; field_simp) hb hb1
      obtain ⟨l', g1, g2, g3, g4⟩ := barnesQList_lencl hV hMV hy hky hl2 hT hterm hi z f _ (k + 1) _ _ (by omega) (by omega) hs' i (by omega)
      refine ⟨l', g1, g2, g3.trans (le_of_eq ?_), g4.trans (le_of_eq ?_)⟩ <;> push_cast <;> ring

/-- The reciprocals of `y` and `y²`, and the list of the terms, at level `w`. -/
def bgInv (A : BarnesPt) (w : ℕ) : Encl := Encl.div (bgV A w) (Encl.exact one) (bgy A w)

def bgQ (A : BarnesPt) (w : ℕ) : Array Encl :=
  (barnesQList (bgV A w) (AzNat.tangentNumbers (bgTerms A w + 1)) (Encl.mul (bgV A w) (bgInv A w) (bgInv A w)) (bgTerms A w + 1) (bgV A w + 8) 1 (bgInv A w)).toArray

/-- The sizes of the terms. -/
theorem barnesTau_facts {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (w : ℕ) {k : ℕ} (hk : 1 ≤ k) (hkj : k ≤ bgTerms A w) :
    barnesTau (xv + bgN A w - 1) k ≤ 16 * ((k : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ k ∧ barnesTau (xv + bgN A w - 1) k ≤ 16 ∧
    stirlingQ (xv + bgN A w - 1) (k + 1) ≤ barnesTau (xv + bgN A w - 1) k := by
  obtain ⟨h1, h2⟩ := bgy_gt hA w
  have hkj' : (k : ℝ) ≤ bgTerms A w := by exact_mod_cast hkj
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have a1 := barnesTau_le (y := xv + bgN A w - 1) hk (by push_cast; linarith)
  have a2 := succ_sq_mul_quarter_pow_le k hk
  have hy : 0 < xv + bgN A w - 1 := by linarith
  refine ⟨a1, by linarith, ?_⟩
  have h3 := stirlingQ_succ hy hk
  have h4 := barnesTau_pos hy hk
  have hk2 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  rw [div_eq_iff hk2.ne'] at h3
  rw [h3, div_mul_eq_mul_div, div_le_iff₀ hy]
  refine mul_le_mul_of_nonneg_left ?_ h4.le
  push_cast; linarith

theorem stirlingCoeffT_one_le : stirlingCoeffT 1 ≤ 1 := by
  have h := bernoulli_div_eq_stirlingCoeffT (le_refl 1)
  norm_num [bernoulli_two] at h
  linarith

theorem gs_barnesTau_last {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) : GS fun w => barnesTau (xv + bgN A w - 1) (bgTerms A w) := by
  have g4 : GS fun w : ℕ => (1 / 4 : ℝ) ^ bgTerms A w :=
    GS.geom (by norm_num) (by norm_num) (c := 18) (by norm_num) (Eventually.of_forall fun w => (bgTerms_facts A w).2.2.2.1)
  refine (GS.pb_mul ((((pb_bgTerms A).add (PB.const 1)).pow 2).const_mul 16) g4).of_le (Eventually.of_forall fun w => ?_)
  have hj := (bgTerms_facts A w).1
  have h1 := (barnesTau_facts hA w (k := bgTerms A w) (by omega) le_rfl).1
  have h0 := (barnesTau_pos (by linarith [(bgy_gt hA w).2] : 0 < xv + bgN A w - 1) (by omega : 1 ≤ bgTerms A w)).le
  rw [abs_of_nonneg h0]
  exact h1.trans (le_abs_self _)

theorem stirlingQ_le_sixteen {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (w : ℕ) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ bgTerms A w + 1) :
    stirlingQ (xv + bgN A w - 1) k ≤ 16 := by
  have h1 := (bgy_gt hA w).2
  have hy0 : 0 < xv + bgN A w - 1 := by linarith
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    unfold stirlingQ
    rw [div_le_iff₀ (pow_pos hy0 _)]
    have := stirlingCoeffT_one_le
    norm_num; linarith
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, h2, h3⟩ := barnesTau_facts hA w (k := i) (by omega) (by omega)
    linarith

theorem bgQ_lw {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) : ∃ lam : ℕ → ℝ, GS lam ∧ ∀ᶠ w in atTop, 0 ≤ lam w ∧
    ∀ i ≤ bgTerms A w, ∃ l, LEncl ((bgQ A w).getD i (Encl.exact zero)) (stirlingQ (xv + bgN A w - 1) (i + 1)) l ∧ 0 ≤ l ∧ l ≤ 3 / 5 ∧
      stirlingQ (xv + bgN A w - 1) (i + 1) * l ≤ 16 * lam w := by
  have hV := bgV_ge A
  have gu : GS fun w => (1 / 2 : ℝ) ^ bgV A w := GS.half_pow hV
  have hi : LW (bgInv A) fun w => 1 / (xv + bgN A w - 1) := LW.div hV (LW.exact toVal_one' one_pos) (bgy_lw hA)
  obtain ⟨l2, g2, e2⟩ := LW.mul hV hi hi
  obtain ⟨l1, g1, e1⟩ := hi
  have gl : GS fun w => l1 w + (bgTerms A w : ℝ) * (l2 w + 6 * (1 / 2 : ℝ) ^ bgV A w) + 12 * (1 / 2 : ℝ) ^ bgV A w :=
    (g1.add (GS.pb_mul (pb_bgTerms A) (g2.add (gu.const_mul 6)))).add (gu.const_mul 12)
  refine ⟨_, gl, ?_⟩
  filter_upwards [e1, e2, gl.eventually_le (by norm_num : (0 : ℝ) < 1 / 2)] with w h1 h2 h3
  have hl1 := h1.1
  have hl2 := h2.1
  have h3' := (le_abs_self _).trans h3
  refine ⟨by positivity, fun i hi => ?_⟩
  have hVw := bgV_ge A w
  have hgt := (bgy_gt hA w).1
  have hj := bgTerms_le A w
  have h16 := fun k (hk : 1 ≤ k) (hkM : k ≤ bgTerms A w + 1) => stirlingQ_le_sixteen hA w hk hkM
  have h2' := h2.2
  have h1' := h1.2
  obtain ⟨y, hyd⟩ : ∃ y, y = xv + bgN A w - 1 := ⟨_, rfl⟩
  rw [← hyd] at h1' h2' hgt h16 ⊢
  have hj0 : (0 : ℝ) ≤ bgTerms A w := Nat.cast_nonneg _
  have hj1 : (1 : ℝ) ≤ bgTerms A w := by exact_mod_cast (by have := (bgTerms_facts A w).1; omega : 1 ≤ bgTerms A w)
  have hy : 0 < y := by linarith
  rw [show 1 / y * (1 / y) = 1 / y ^ 2 by rw [sq]; field_simp] at h2'
  obtain ⟨l, a1, a2, a3, a4⟩ := barnesQList_lencl (V := bgV A w) (by omega) (M := bgTerms A w + 1) (by omega) hy (by push_cast; linarith) hl2 (by norm_num) h16 h2'
    (Encl.exact zero) (bgTerms A w + 1) (bgV A w + 8) 1 (bgInv A w) (l1 w) le_rfl (by omega)
    (SeriesState.first (by simpa using h1') hl1 (h16 1 le_rfl (by omega))) i (by omega)
  rw [add_comm 1 i] at a1 a4
  have hi' : (i : ℝ) ≤ bgTerms A w := by exact_mod_cast hi
  have h5 := mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ l2 w + 6 * (1 / 2 : ℝ) ^ bgV A w)
  have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ bgV A w := by positivity
  refine ⟨l, ?_, a2, by linarith, by linarith⟩
  unfold bgQ
  simpa using a1

/-- **The two sums**, level by level. -/
theorem barnesMuSum_aw {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) :
    AW (fun w => barnesMuSum (bgV A w) (w + bgE A w) (bgTerms A w) (bgQ A w)) fun w => DLMF.stirlingMu (xv + bgN A w - 1) := by
  obtain ⟨lam, glam, hQ⟩ := bgQ_lw hA
  have hy0 (w : ℕ) : 0 < xv + bgN A w - 1 := by linarith [(bgy_gt hA w).2]
  have h := altTable_aw (V := bgV A) (M := fun w => bgTerms A w + 1) (wt := fun w => w + bgE A w) (term := fun w k => (bgQ A w).getD (k - 1) (Encl.exact zero))
    (t := fun w => stirlingQ (xv + bgN A w - 1)) (μ := fun w => DLMF.stirlingMu (xv + bgN A w - 1)) (bgV_ge A) (fun w => Nat.le_add_right _ _)
    (by simpa using (pb_bgTerms A).add (PB.const 1)) (fun w => by omega) glam
    (hQ.mono fun w h => ⟨h.1, fun k hk hkM => by
      obtain ⟨l, a1, a2, a3, a4⟩ := h.2 (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk] at a1 a4
      exact ⟨l, a1, a2, by linarith, a4⟩⟩)
    (fun w k hk => stirlingQ_pos (hy0 w) hk) (fun w k hk hkM => stirlingQ_le_sixteen hA w hk hkM)
    (fun w k hk => stirlingMu_alt (hy0 w) hk)
    (((gs_barnesTau_last hA).const_mul 2).of_le (Eventually.of_forall fun w => by
      have hj := (bgTerms_facts A w).1
      have h3 := (barnesTau_facts hA w (k := bgTerms A w) (by omega) le_rfl).2.2
      have h0 := stirlingQ_pos (hy0 w) (by omega : 1 ≤ bgTerms A w + 1)
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by linarith) (le_abs_self _)))
  exact h

theorem barnesNuSum_aw {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) :
    AW (fun w => barnesNuSum (bgV A w) (w + bgE A w) (bgTerms A w) (bgQ A w)) fun w => barnesNu (xv + bgN A w - 1) := by
  obtain ⟨lam, glam, hQ⟩ := bgQ_lw hA
  have hy0 (w : ℕ) : 0 < xv + bgN A w - 1 := by linarith [(bgy_gt hA w).2]
  have hle (w k : ℕ) (hk : 1 ≤ k) : barnesTau (xv + bgN A w - 1) k / (xv + bgN A w - 1) ≤ barnesTau (xv + bgN A w - 1) k :=
    div_le_self (barnesTau_pos (hy0 w) hk).le (by linarith [(bgy_gt hA w).2])
  exact altTable_aw (V := bgV A) (M := bgTerms A) (wt := fun w => w + bgE A w)
    (term := fun w k => Encl.div (bgV A w) ((bgQ A w).getD k (Encl.exact zero)) (Encl.nat (2 * k)))
    (t := fun w k => barnesTau (xv + bgN A w - 1) k / (xv + bgN A w - 1)) (μ := fun w => barnesNu (xv + bgN A w - 1)) (bgV_ge A) (fun w => Nat.le_add_right _ _)
    (pb_bgTerms A) (fun w => by have := (bgTerms_facts A w).1; omega) (glam.add ((GS.half_pow (bgV_ge A)).const_mul 6))
    (hQ.mono fun w h => by
      have hVw := bgV_ge A w
      have : NeZero (bgV A w) := ⟨by omega⟩
      have h1 := h.1
      have hu0 : (0 : ℝ) < (1 / 2 : ℝ) ^ bgV A w := by positivity
      have hu64 : (1 / 2 : ℝ) ^ bgV A w ≤ 1 / 2 ^ 64 := by
        rw [← one_div_pow]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      refine ⟨by positivity, fun k hk hkM => ?_⟩
      obtain ⟨l, a1, a2, a3, a4⟩ := h.2 k hkM
      have h2 := a1.div (w := bgV A w) (half_pow_le_eighth (by omega)) (LEncl.nat (n := 2 * k) (by omega))
      rw [add_zero] at h2
      have hq := stirlingQ_pos (hy0 w) (by omega : 1 ≤ k + 1)
      have hq16 := stirlingQ_le_sixteen hA w (by omega : 1 ≤ k + 1) (by omega)
      have hk1 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
      have hle' := div_le_self hq.le hk1
      rw [← stirlingQ_succ (hy0 w) hk]
      refine ⟨_, h2, by positivity, by norm_num at hu64; linarith, ?_⟩
      have b1 := mul_le_mul_of_nonneg_right hle' (by positivity : 0 ≤ l + 6 * (1 / 2 : ℝ) ^ bgV A w)
      have b2 := mul_le_mul_of_nonneg_right hq16 (by positivity : 0 ≤ 6 * (1 / 2 : ℝ) ^ bgV A w)
      rw [mul_add] at b1
      linarith)
    (fun w k hk => div_pos (barnesTau_pos (hy0 w) hk) (hy0 w)) (fun w k hk hkM => (hle w k hk).trans (barnesTau_facts hA w hk hkM).2.1)
    (fun w k hk => barnesNu_alt (hy0 w) hk)
    (((gs_barnesTau_last hA).const_mul 2).of_le (Eventually.of_forall fun w => by
      have hj := (bgTerms_facts A w).1
      have h3 := hle w (bgTerms A w) (by omega)
      have h0 := div_pos (barnesTau_pos (hy0 w) (by omega : 1 ≤ bgTerms A w)) (hy0 w)
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by linarith) (le_abs_self _)))

/-! ### The enclosure of `ln |G(x)|` -/

/-- The enclosure of the product at level `w` (`1` when `barnesProd` gives nothing). -/
def bgW (A : BarnesPt) (w : ℕ) : Encl := ((barnesProd A w (bgV A w) (bgN A w)).map (·.2)).getD (Encl.exact one)

/-- The enclosure of `ln |G(x)|` at level `w`, on the product `bgW`. -/
def bgL (A : BarnesPt) (w : ℕ) : Encl :=
  let T := AzNat.tangentNumbers (bgTerms A w + 1)
  Encl.sub (bgV A w) (barnesPtLn A w T (bgW A w) (glaisherKinkelinParts w T).1) (glaisherKinkelinParts w T).2

theorem bgProd_some {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (hnz : ∀ m : ℕ, xv ≠ -m) (w : ℕ) :
    ∃ neg : Bool, barnesProd A w (bgV A w) (bgN A w) = some (neg, bgW A w) ∧
      LEncl (bgW A w) (∏ j ∈ range (bgN A w), |xv + j| ^ (j + 1)) (80 * ((bgN A w : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ bgV A w) := by
  have hVw := bgV_ge A w
  have : NeZero (bgV A w) := ⟨by omega⟩
  obtain ⟨neg, P, h1, h2, -⟩ := barnesProd_spec hA hnz w (V := bgV A w) (half_pow_le_eighth (by omega)) (N := bgN A w)
    (by linarith [(bgy_gt hA w).2]) (bgN_sq_le A w)
  have hW : bgW A w = P := by unfold bgW; rw [h1]; rfl
  rw [hW]; exact ⟨neg, h1, h2⟩

theorem barnesDirEncl_eq {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv) (hnz : ∀ m : ℕ, xv ≠ -m) (w : ℕ) :
    ∃ neg : Bool, barnesDirEncl A w = some (neg, bgL A w) := by
  obtain ⟨neg, h1, -⟩ := bgProd_some hA hnz w
  exact ⟨neg, by unfold barnesDirEncl barnesPtEncl; dsimp only; rw [h1]; rfl⟩

theorem AW.mulC {V : ℕ → ℕ} {a b : ℕ → Encl} {x y : ℕ → ℝ} (hV : ∀ w, w + 64 ≤ V w) (ha : AW a x) (hb : AW b y) (h0 : ∀ᶠ w in atTop, 0 ≤ y w) :
    AW (fun w => Encl.mulC (V w) (a w) (b w)) fun w => x w * y w := AW.mulPosClamp hV ha hb h0

/-- **The enclosure of `ln |G(x)|` has a width that tends to `0`.** -/
theorem bgL_tw {A : BarnesPt} {xv : ℝ} (hA : BarnesPtArg A xv)
    (hnz : ∀ m : ℕ, xv ≠ -m) : ∃ v : ℕ → ℝ, TW (bgL A) v := by
  have hV := bgV_ge A
  have pbV := pb_bgV hA
  have pbN := pb_bgN hA
  have pby : PB fun w : ℕ => xv + bgN A w - 1 := ((PB.const xv).add pbN).sub (PB.const 1)
  have hygt (w : ℕ) := (bgy_gt hA w).2
  have y := bgy_aw hA
  have yl := bgy_lw hA
  have y2 : AW (fun w => Encl.mul (bgV A w) (bgy A w) (bgy A w)) fun w => (xv + bgN A w - 1) * (xv + bgN A w - 1) := (LW.mul hV yl yl).toAW (pby.mul pby)
  have N : AW (fun w => Encl.nat (bgN A w)) fun w => (bgN A w : ℝ) := AW.nat pbN
  have hN0 : ∀ᶠ w : ℕ in atTop, (0 : ℝ) ≤ bgN A w := Eventually.of_forall fun w => Nat.cast_nonneg _
  have half : AW (fun w => Encl.div (bgV A w) (Encl.exact one) (Encl.nat 2)) fun _ => 1 / ((2 : ℕ) : ℝ) :=
    (LW.div hV (LW.exact toVal_one' one_pos) (LW.nat (n := fun _ => 2) (fun _ => by norm_num))).toAW (PB.const _)
  have h12 : AW (fun w => Encl.div (bgV A w) (Encl.exact one) (Encl.nat 12)) fun _ => 1 / ((12 : ℕ) : ℝ) :=
    (LW.div hV (LW.exact toVal_one' one_pos) (LW.nat (n := fun _ => 12) (fun _ => by norm_num))).toAW (PB.const _)
  have c := AW.sub hV (AW.sub hV y2.half h12) (AW.mulC hV (AW.add hV y half) N hN0)
  have lny := LW.ln hV pbV yl (G := fun w => xv + bgN A w - 1) pby (fun w => by
    have h1 := hygt w
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < xv + bgN A w - 1)
    linarith)
  have s1 := AW.mulC hV c lny (Eventually.of_forall fun w => Real.log_nonneg (by linarith [hygt w]))
  have ln2pi := (LW.ln hV pbV (LW.mul hV (LW.nat (n := fun _ => 2) (fun _ => by norm_num))
    (LW.pi hV)) (G := fun _ => 3) (PB.const 3) (fun _ => by
      simpa using abs_log_two_pi_le)).half
  have s2 := AW.mulC hV (AW.sub hV (bgX_aw hA) (AW.exact toVal_one')) (AW.add hV ln2pi (barnesMuSum_aw hA)) (Eventually.of_forall fun w => by
    have h1 := (DLMF.stirlingMu_bounds (by linarith [hygt w] : 0 < xv + bgN A w - 1)).1
    have h2 : 0 ≤ Real.log (((2 : ℕ) : ℝ) * Real.pi) := Real.log_nonneg (by push_cast; linarith [Real.pi_gt_three])
    exact add_nonneg (div_nonneg h2 zero_le_two) h1)
  have s3 := AW.sub hV (AW.mulC hV y N hN0) (AW.sub hV y2 y2.half.half)
  have s4 := AW.mulC hV (barnesNuSum_aw hA) y (Eventually.of_forall fun w => by linarith [hygt w])
  -- the product
  obtain ⟨d, hd0, -, hd⟩ := exists_pos_le_abs_add hnz
  have gu : GS fun w => (1 / 2 : ℝ) ^ bgV A w := GS.half_pow hV
  have Wl : LW (bgW A) fun w => ∏ j ∈ range (bgN A w), |xv + j| ^ (j + 1) :=
    ⟨fun w => 80 * ((bgN A w : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ bgV A w, GS.pb_mul (((pbN.add (PB.const 1)).pow 2).const_mul 80) gu,
      Eventually.of_forall fun w => ⟨by positivity, (bgProd_some hA hnz w).choose_spec.2⟩⟩
  have Hl := hyperFst_lw fun w => AzNat.tangentNumbers (bgTerms A w + 1)
  have hHlog {w : ℕ} (hw : 2 ≤ hyperLog w) : |Real.log (hyperScaled w)| ≤ 2 * |glaisherC| + 2 := by
    have h1 := hyper_identity hw
    have h2 := hyperV_bounds hw
    rw [show Real.log (hyperScaled w) = glaisherC - hyperV w by linarith]
    exact (abs_sub _ _).trans (by linarith)
  have hPpos (w : ℕ) : 0 < ∏ j ∈ range (bgN A w), |xv + j| ^ (j + 1) := prod_pos fun j _ => pow_pos (abs_pos.mpr fun h => hnz j (by linarith)) _
  have lnP := LW.ln hV pbV (LW.div hV Wl Hl)
    (G := fun w => ((bgN A w : ℕ) : ℝ) ^ 2 * (|xv| + (bgN A w : ℕ) + 1 / d) + (2 * |glaisherC| + 2 + |Real.log (hyperScaled 0)| + |Real.log (hyperScaled 1)|))
    (((pbN.pow 2).mul (((PB.const |xv|).add pbN).add (PB.const (1 / d)))).add (PB.const _))
    (fun w => by
      have h1 := abs_log_barnesProd_le hd0 hd (bgN A w)
      have a0 := abs_nonneg (Real.log (hyperScaled 0))
      have a1 := abs_nonneg (Real.log (hyperScaled 1))
      have a2 := abs_nonneg glaisherC
      have h2 : |Real.log (hyperScaled w)| ≤ 2 * |glaisherC| + 2 + |Real.log (hyperScaled 0)| + |Real.log (hyperScaled 1)| := by
        rcases Nat.lt_or_ge w 2 with h | h
        · interval_cases w <;> linarith
        · linarith [hHlog (two_le_hyperLog h)]
      have h3 : (0 : ℝ) < hyperScaled w := by unfold hyperScaled; exact div_pos (hyperVal_pos _) (by positivity)
      rw [Real.log_div (hPpos w).ne' h3.ne']
      exact (abs_sub _ _).trans (add_le_add h1 h2))
  have hmain := (AW.add hV (AW.sub hV (AW.add hV (AW.add hV s1 s2) s3) s4) lnP).toTW
  exact ⟨_, TW.sub hV hmain (hyperSnd_tw fun w => (bgTerms_facts A w).2.2.1)⟩

/-- At the large levels the bracket is the direct one. -/
theorem barnesGLnEnclOf_eq {A : BarnesIn} {xv : ℝ} (hA : BarnesArg A xv) (hnz : ∀ m : ℕ, xv ≠ -m) :
    ∀ᶠ w in atTop, ∃ neg : Bool, barnesGLnEnclOf A w = some (neg, bgL A.toBarnesPt w) := by
  obtain ⟨W, hW⟩ := hA.refl_none
  filter_upwards [eventually_ge_atTop W] with w hw
  unfold barnesGLnEnclOf
  rw [hW w hw]
  exact barnesDirEncl_eq hA.pt hnz w

/-- **The core of `G(x)` converges** off the zeros of `G`. -/
theorem barnesGCoreOf_coreConv {A : BarnesIn} {xv : ℝ} (hA : BarnesArg A xv)
    (hnz : ∀ m : ℕ, xv ≠ -m) : CoreConv (barnesGCoreOf A) (barnesGR xv) := by
  obtain ⟨v, -, E, hE, hev⟩ := bgL_tw hA.pt hnz
  obtain ⟨ht, hevE⟩ := gammaExpEncl_eventually false (Real.log |barnesGR xv|) hE
  simp only [Bool.false_eq_true, ↓reduceIte] at ht hevE
  refine ⟨_, ht, ?_⟩
  filter_upwards [hev, hevE, eventually_ge_atTop 64, barnesGLnEnclOf_eq hA hnz] with w h1 h2 h3 h4
  obtain ⟨neg, hc⟩ := h4
  obtain ⟨hpos, hL⟩ := barnesGLnEnclOf_spec hA hnz h3 hc
  have habs := sign_mul_eq_abs hpos
  rw [habs] at hL
  have hB0 : 0 < |barnesGR xv| := habs ▸ hpos
  obtain ⟨b, hb, hb1, hb2⟩ := h2 (bgL A.toBarnesPt w) (h1.of_isEncl hL)
  rw [Real.exp_log hB0] at hb1 hb2
  refine ⟨neg, b, ?_, ?_, ?_⟩
  · unfold barnesGCoreOf
    rw [hc]
    simp [hb]
  · rw [habs]; exact hb1
  · rw [habs]; exact hb2

/-- The core of `G(x)` converges at a float off the zeros of `G`. -/
theorem barnesGCore_coreConv {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hnz : ∀ m : ℕ, xv ≠ -m) : CoreConv (barnesGCore x) (barnesGR xv) :=
  barnesGCoreOf_coreConv (barnesArg_float hx) hnz

/-- **The enclosure of `ln |G(x)|` converges**: at every large level `barnesGLnEnclOf` answers,
with a width that tends to `0`. -/
theorem barnesGLnEnclOf_conv {A : BarnesIn} {xv : ℝ} (hA : BarnesArg A xv)
    (hnz : ∀ m : ℕ, xv ≠ -m) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, ∃ (neg : Bool) (L : Encl),
      barnesGLnEnclOf A w = some (neg, L) ∧ AEncl L (Real.log |barnesGR xv|) (ε w) := by
  obtain ⟨v, -, E, hE, hev⟩ := bgL_tw hA.pt hnz
  refine ⟨E, hE, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 64, barnesGLnEnclOf_eq hA hnz] with w h1 h3 h4
  obtain ⟨neg, hc⟩ := h4
  obtain ⟨hpos, hL⟩ := barnesGLnEnclOf_spec hA hnz h3 hc
  rw [sign_mul_eq_abs hpos] at hL
  exact ⟨neg, _, hc, h1.of_isEncl hL⟩

end Azurite.AzBigExpFloat
