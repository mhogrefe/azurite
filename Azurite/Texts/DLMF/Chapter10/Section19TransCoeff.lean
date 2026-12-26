/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# The transition-region coefficients `P_k`, `Q_k`, `R_k`, `S_k` (DLMF 10.19.10–10.19.15)

Saddle-point generation (Olver 1952): in `H⁽¹⁾_ν(x) = (πi)⁻¹ ∫ e^{x sinh t − νt} dt` at
`x = ν + aν^{1/3}`, `t = ν^{−1/3}s`, the exponent is `s³/6 + as + ∑_{j≥1} ε^j c_j(a, s)` with
`ε = ν^{−2/3}` and `c_j = s^{2j+3}/(2j+3)! + a s^{2j+1}/(2j+1)!`. Writing
`exp(∑_{j≥1} ε^j c_j) = ∑_k ε^k e_k(a, s)` (`k e_k = ∑_{j=1}^{k} j c_j e_{k−j}`, `transE`), and
`∫ s^m e^{s³/6+as} ds = ∂_a^m F` with `F″ = −2aF` (`F = 2^{1/3} Ai(−2^{1/3}a)`), so that
`∂_a^m F = α_m F + β_m F′` (`transAlBe`), every `e_k` reduces to `A_k F + B_k F′` (`transReduce`):
`P_k = A_k`, `Q_k = −B_{k+1}`. For the derivatives the integrand carries the extra factor
`sinh t = ∑_m ε^m ν^{−1/3} s^{2m+1}/(2m+1)!`; reducing `e′_k = ∑_{m≤k} s^{2m+1}/(2m+1)! e_{k−m}`
gives `R_k = B′_k`, `S_k = A′_{k+1}`.

All polynomials are computable lists of rational coefficients (`QPoly`, lowest degree first;
bivariate `BPoly` = list of `QPoly` indexed by the power of `s`), built by structural recursion, so
that DLMF's printed values are checked by the kernel (`transP_vals` etc.).
-/

namespace Azurite.DLMF

/-! ### Polynomial lists -/

/-- A polynomial in `a` over `ℚ`, lowest degree first. -/
abbrev QPoly := List ℚ

def tlAdd : QPoly → QPoly → QPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: tlAdd p q

def tlScale (c : ℚ) (p : QPoly) : QPoly := p.map (c * ·)

def tlMul : QPoly → QPoly → QPoly
  | [], _ => []
  | a :: p, q => tlAdd (tlScale a q) (0 :: tlMul p q)

def tlDerivAux : ℕ → QPoly → QPoly
  | _, [] => []
  | n, a :: p => ((n : ℚ) * a) :: tlDerivAux (n + 1) p

/-- `d/da`. -/
def tlDeriv : QPoly → QPoly
  | [] => []
  | _ :: p => tlDerivAux 1 p

/-- Drop trailing zeros. -/
def tlNorm (p : QPoly) : QPoly := (p.reverse.dropWhile (· == 0)).reverse

/-- A polynomial in `(a, s)`: the coefficient of `sʲ` is the `j`-th entry. -/
abbrev BPoly := List QPoly

def tlBAdd : BPoly → BPoly → BPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => tlAdd a b :: tlBAdd p q

def tlBScale (c : ℚ) (p : BPoly) : BPoly := p.map (tlScale c)

def tlBMulq (c : QPoly) (p : BPoly) : BPoly := p.map (tlMul c)

def tlBMul : BPoly → BPoly → BPoly
  | [], _ => []
  | a :: p, q => tlBAdd (tlBMulq a q) ([] :: tlBMul p q)

/-- `c · s^j` as a `BPoly`. -/
def tlBMono (c : QPoly) : ℕ → BPoly
  | 0 => [c]
  | j + 1 => [] :: tlBMono c j

/-! ### The generating procedure -/

/-- `c_j = s^{2j+3}/(2j+3)! + a s^{2j+1}/(2j+1)!`. -/
def transC (j : ℕ) : BPoly :=
  tlBAdd (tlBMono [1 / ((2 * j + 3).factorial : ℚ)] (2 * j + 3))
    (tlBMono [0, 1 / ((2 * j + 1).factorial : ℚ)] (2 * j + 1))

/-- `∑_{j=1}^{k} j c_j e_{k−j}`, from the list `[e_0, …, e_{k−1}]`. -/
def transNext (l : List BPoly) (k : ℕ) : BPoly :=
  ((List.range k).map fun i =>
    tlBScale ((i + 1 : ℕ) : ℚ) (tlBMul (transC (i + 1)) (l.getD (k - 1 - i) []))).foldr tlBAdd []

/-- `[e_0, …, e_k]`. -/
def transEList : ℕ → List BPoly
  | 0 => [[[1]]]
  | k + 1 => let l := transEList k; l ++ [tlBScale (1 / ((k + 1 : ℕ) : ℚ)) (transNext l (k + 1))]

/-- `e_k(a, s)`: the coefficient of `εᵏ` in `exp(∑_{j≥1} εʲ c_j)`. -/
def transE (k : ℕ) : BPoly := (transEList k).getD k []

/-- `∂_a^m F = α_m F + β_m F′` given `F″ = −2aF`. -/
def transAlBe : ℕ → QPoly × QPoly
  | 0 => ([1], [])
  | m + 1 =>
    let p := transAlBe m
    (tlAdd (tlDeriv p.1) (tlMul [0, -2] p.2), tlAdd p.1 (tlDeriv p.2))

/-- Replace `s^m` by `∂_a^m F`: the coefficients of `F` and `F′`. -/
def transReduceAux : ℕ → BPoly → QPoly × QPoly
  | _, [] => ([], [])
  | m, c :: e =>
    let r := transReduceAux (m + 1) e
    let ab := transAlBe m
    (tlAdd (tlMul c ab.1) r.1, tlAdd (tlMul c ab.2) r.2)

def transReduce (e : BPoly) : QPoly × QPoly := transReduceAux 0 e

/-- `e′_k = ∑_{m ≤ k} s^{2m+1}/(2m+1)! · e_{k−m}` (the factor `sinh t`). -/
def transED (k : ℕ) : BPoly :=
  ((List.range (k + 1)).map fun m =>
    tlBMul (tlBMono [1 / ((2 * m + 1).factorial : ℚ)] (2 * m + 1)) (transE (k - m))).foldr tlBAdd []

/-- **`P_k`** (10.19.10). -/
def transPq (k : ℕ) : QPoly := tlNorm (transReduce (transE k)).1

/-- **`Q_k`** (10.19.11). -/
def transQq (k : ℕ) : QPoly := tlNorm (tlScale (-1) (transReduce (transE (k + 1))).2)

/-- **`R_k`** (10.19.14). -/
def transRq (k : ℕ) : QPoly := tlNorm (transReduce (transED k)).2

/-- **`S_k`** (10.19.15). -/
def transSq (k : ℕ) : QPoly := tlNorm (transReduce (transED (k + 1))).1

/-! ### DLMF's printed values -/

theorem transPq_vals :
    transPq 0 = [1] ∧ transPq 1 = [0, -1/5] ∧ transPq 2 = [0, 0, 3/35, 0, 0, -9/100] ∧
      transPq 3 = [-1/225, 0, 0, -173/3150, 0, 0, 957/7000] ∧
      transPq 4 = [0, 947/346500, 0, 0, 5903/138600, 0, 0, -23573/147000, 0, 0, 27/20000] := by
  decide +kernel

theorem transQq_vals :
    transQq 0 = [0, 0, 3/10] ∧ transQq 1 = [1/70, 0, 0, -17/70] ∧
      transQq 2 = [0, -37/3150, 0, 0, 611/3150, 0, 0, -9/1000] ∧
      transQq 3 = [0, 0, 79/12375, 0, 0, -110767/693000, 0, 0, 549/28000] := by
  decide +kernel

theorem transRq_vals :
    transRq 0 = [1] ∧ transRq 1 = [0, -4/5] ∧ transRq 2 = [0, 0, 57/70, 0, 0, -9/100] ∧
      transRq 3 = [23/3150, 0, 0, -2617/3150, 0, 0, 699/3500] ∧
      transRq 4 = [0, -1159/115500, 0, 0, 3889/4620, 0, 0, -46631/147000, 0, 0, 27/20000] := by
  decide +kernel

theorem transSq_vals :
    transSq 0 = [-1/5, 0, 0, 3/5] ∧ transSq 1 = [0, 1/5, 0, 0, -131/140] ∧
      transSq 2 = [0, 0, -593/3150, 0, 0, 5437/4500, 0, 0, -9/500] ∧
      transSq 3 = [947/346500, 0, 0, 31727/173250, 0, 0, -999443/693000, 0, 0, 369/7000] := by
  decide +kernel

end Azurite.DLMF
