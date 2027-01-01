/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Formal

@[expose] public section

/-!
# Weights in `ℝ[w, y, p]`: the size of DLMF's coefficients as `ζ → ±∞`

As `ζ → −∞`, `|w| = |ζ|^{1/2}`, `|y| = |ζ|^{−1/2}` and `|p| ≍ |ζ|^{−3/2}`; so the monomial `wᵃyᵇpᶜ`
has size `|ζ|^{(a − b − 3c)/2}`. `UfWt c K f` says every monomial of `f` has `a − b + c·(deg p) ≤ K`
(doubled weights). The derivation `d/dζ` lowers the weight by `2` (`UfWt.ufDpoly`, for `c = −3`).
As `ζ → +∞`, `p → 1` super-exponentially fast, and setting `p = 1` (`ufPi`) intertwines `d/dζ`
with the derivation `ufD0` of `ℝ[w, y]` (`ufPi_ufDpoly`), which lowers the weight with `c = 0`.
-/

open MvPolynomial

namespace Azurite.DLMF

/-- The doubled weight `a − b + c·(deg p)` of a monomial. -/
def ufWtOf (c : ℤ) (m : Fin 3 →₀ ℕ) : ℤ := (m 0 : ℤ) - m 1 + c * m 2

/-- Every monomial of `f` has doubled weight `≤ K`. -/
def UfWt (c K : ℤ) (f : UfPoly) : Prop := ∀ m ∈ f.support, ufWtOf c m ≤ K

namespace UfWt

variable {c K L : ℤ} {f g : UfPoly}

theorem mono (h : UfWt c K f) (hKL : K ≤ L) : UfWt c L f := fun m hm => (h m hm).trans hKL

theorem zero : UfWt c K 0 := fun m hm => by simp at hm

theorem add (hf : UfWt c K f) (hg : UfWt c K g) : UfWt c K (f + g) := fun m hm => by
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact hf m h
  · exact hg m h

theorem neg (hf : UfWt c K f) : UfWt c K (-f) := fun m hm => hf m (by simpa using hm)

theorem sub (hf : UfWt c K f) (hg : UfWt c K g) : UfWt c K (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem mul (hf : UfWt c K f) (hg : UfWt c L g) : UfWt c (K + L) (f * g) := fun m hm => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f g hm)
  have h1 := hf a ha
  have h2 := hg b hb
  simp only [ufWtOf, add_apply, Nat.cast_add] at h1 h2 ⊢
  linarith

theorem C_mul (hf : UfWt c K f) (r : ℝ) : UfWt c K (C r * f) := fun m hm => by
  rw [mem_support_iff, coeff_C_mul] at hm
  exact hf m (mem_support_iff.2 (right_ne_zero_of_mul hm))

theorem C' (r : ℝ) : UfWt c 0 (C r) := fun m hm => by
  rw [support_C] at hm
  split_ifs at hm
  · simp at hm
  · rw [Finset.mem_singleton] at hm; subst hm; simp [ufWtOf]

theorem X0 : UfWt c 1 (X 0) := fun m hm => by
  rw [support_X, Finset.mem_singleton] at hm; subst hm; simp [ufWtOf]

theorem X1 : UfWt c (-1) (X 1) := fun m hm => by
  rw [support_X, Finset.mem_singleton] at hm; subst hm; simp [ufWtOf]

theorem X2 : UfWt c c (X 2) := fun m hm => by
  rw [support_X, Finset.mem_singleton] at hm; subst hm; simp [ufWtOf]

theorem pow (hf : UfWt c K f) (n : ℕ) : UfWt c (n * K) (f ^ n) := by
  induction n with
  | zero => simpa using (C' (c := c) 1)
  | succ n ih => rw [pow_succ]; convert ih.mul hf using 1; push_cast; ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → UfPoly} (h : ∀ i ∈ s, UfWt c K (F i)) :
    UfWt c K (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : UfWt c K 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem nsmul (hf : UfWt c K f) (n : ℕ) : UfWt c K (n • f) := fun m hm => by
  rw [mem_support_iff, AddMonoidAlgebra.coeff_smul, smul_apply, nsmul_eq_mul] at hm
  exact hf m (mem_support_iff.2 (right_ne_zero_of_mul hm))

theorem smul (hf : UfWt c K f) (r : ℝ) : UfWt c K (r • f) := fun m hm => by
  rw [mem_support_iff, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hm
  exact hf m (mem_support_iff.2 (right_ne_zero_of_mul hm))

/-- `d(Xⁿ)` for a derivation lowering `X` by `2`. -/
theorem deriv_pow {d : Derivation ℝ UfPoly UfPoly} {x : UfPoly} {w : ℤ} (hx : UfWt c w x)
    (hdx : UfWt c (w - 2) (d x)) (n : ℕ) : UfWt c (n * w - 2) (d (x ^ n)) := by
  rw [Derivation.leibniz_pow]
  rcases n with _ | n
  · simp only [zero_smul]; exact zero
  · refine nsmul ?_ _
    rw [smul_eq_mul, Nat.add_sub_cancel]
    convert (hx.pow n).mul hdx using 1
    push_cast; ring

end UfWt

/-- **A derivation lowering each variable by `2` lowers every polynomial by `2`.** -/
theorem UfWt.derivation {c : ℤ} {d : Derivation ℝ UfPoly UfPoly}
    (h0 : UfWt c (1 - 2) (d (X 0))) (h1 : UfWt c (-1 - 2) (d (X 1)))
    (h2 : UfWt c (c - 2) (d (X 2))) {K : ℤ} {f : UfPoly} (hf : UfWt c K f) :
    UfWt c (K - 2) (d f) := by
  classical
  rw [f.as_sum, map_sum]
  refine UfWt.sum _ fun m hm => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three,
    ← smul_eq_C_mul, d.map_smul]
  refine UfWt.smul ?_ _
  have hK := hf m hm
  simp only [ufWtOf] at hK
  have a0 := UfWt.deriv_pow (UfWt.X0 (c := c)) h0 (m 0)
  have a1 := UfWt.deriv_pow (UfWt.X1 (c := c)) h1 (m 1)
  have a2 := UfWt.deriv_pow (UfWt.X2 (c := c)) h2 (m 2)
  have p0 := (UfWt.X0 (c := c)).pow (m 0)
  have p1 := (UfWt.X1 (c := c)).pow (m 1)
  have p2 := (UfWt.X2 (c := c)).pow (m 2)
  simp only [Derivation.leibniz, smul_eq_mul]
  have i1 : UfWt c ((m 0 : ℤ) - m 1 - 2) (X 0 ^ m 0 * d (X 1 ^ m 1)) :=
    (p0.mul a1).mono (by linarith)
  have i2 : UfWt c ((m 0 : ℤ) - m 1 - 2) (X 1 ^ m 1 * d (X 0 ^ m 0)) :=
    (p1.mul a0).mono (by linarith)
  exact (((p0.mul p1).mul a2).mono (by linarith)).add ((p2.mul (i1.add i2)).mono (by linarith))


/-- An algebra map sending each variable to something of its weight preserves weights. -/
theorem UfWt.algHom {c : ℤ} (φ : UfPoly →ₐ[ℝ] UfPoly) (h0 : UfWt c 1 (φ (X 0)))
    (h1 : UfWt c (-1) (φ (X 1))) (h2 : UfWt c c (φ (X 2))) {K : ℤ} {f : UfPoly}
    (hf : UfWt c K f) : UfWt c K (φ f) := by
  classical
  rw [f.as_sum, map_sum]
  refine UfWt.sum _ fun m hm => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three,
    ← smul_eq_C_mul, map_smul, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine UfWt.smul (((h0.pow _).mul (h1.pow _)).mul (h2.pow _) |>.mono ?_) _
  have hK := hf m hm
  simp only [ufWtOf] at hK
  linarith

theorem UfWt.ofNat' {c : ℤ} (n : ℕ) [n.AtLeastTwo] : UfWt c 0 (OfNat.ofNat n : UfPoly) := by
  rw [← map_ofNat (C (R := ℝ) (σ := Fin 3)) n]; exact UfWt.C' _

theorem UfWt.one' {c : ℤ} : UfWt c 0 (1 : UfPoly) := by
  rw [← map_one (C (R := ℝ) (σ := Fin 3))]; exact UfWt.C' _

/-- `d/dζ` lowers the weight (`ζ → −∞`, `c = −3`). -/
theorem UfWt.dpoly {K : ℤ} {f : UfPoly} (hf : UfWt (-3) K f) : UfWt (-3) (K - 2) (ufDpoly f) := by
  refine UfWt.derivation ?_ ?_ ?_ hf
  · rw [ufDpoly, mkDerivation_X]; exact (UfWt.X1.C_mul _).mono (by norm_num)
  · rw [ufDpoly, mkDerivation_X]
    exact (((UfWt.X1.pow 3).C_mul _).neg).mono (by norm_num)
  · rw [ufDpoly, mkDerivation_X]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hp2 : UfWt (-3) (-6) (X 2 ^ 2) := by simpa using UfWt.X2.pow (c := -3) 2
    exact ((UfWt.X0.mul hp2).mul (UfWt.one'.sub (hp2.mono (by norm_num)))).mono (by norm_num)

/-- Setting `p = 1`. -/
noncomputable def ufPi : UfPoly →ₐ[ℝ] UfPoly := aeval ![X 0, X 1, 1]

/-- `d/dζ` after `p = 1`: `dw/dζ = y/2`, `dy/dζ = −y³/2`. -/
noncomputable def ufD0 : Derivation ℝ UfPoly UfPoly :=
  mkDerivation ℝ ![C (1 / 2) * X 1, -(C (1 / 2) * X 1 ^ 3), 0]

/-- **`p = 1` intertwines `d/dζ` with `ufD0`** (since `dp/dζ` has the factor `1 − p²`). -/
theorem ufPi_ufDpoly (f : UfPoly) : ufPi (ufDpoly f) = ufD0 (ufPi f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ufPi, ufD0, ufDpoly]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [ufPi, ufD0, ufDpoly]

theorem UfWt.d0 {K : ℤ} {f : UfPoly} (hf : UfWt 0 K f) : UfWt 0 (K - 2) (ufD0 f) := by
  refine UfWt.derivation ?_ ?_ ?_ hf
  · rw [ufD0, mkDerivation_X]; exact (UfWt.X1.C_mul _).mono (by norm_num)
  · rw [ufD0, mkDerivation_X]
    exact (((UfWt.X1.pow 3).C_mul _).neg).mono (by norm_num)
  · rw [ufD0, mkDerivation_X]; exact UfWt.zero

theorem UfWt.pi {K : ℤ} {f : UfPoly} (hf : UfWt 0 K f) : UfWt 0 K (ufPi f) :=
  UfWt.algHom _ (by simp [ufPi]; exact UfWt.X0) (by simp [ufPi]; exact UfWt.X1)
    (by simpa [ufPi] using UfWt.C' 1) hf

theorem UfWt.aeval_X2 {c : ℤ} (hc : c ≤ 0) (f : Polynomial ℝ) :
    UfWt c 0 (Polynomial.aeval (X 2 : UfPoly) f) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine UfWt.sum _ fun n _ => UfWt.smul ((UfWt.X2.pow n).mono ?_) _
  nlinarith [n.cast_nonneg (α := ℤ)]

/-! ### Polynomial forms of `A_k` and `ψ` -/

/-- A polynomial representing `A_k` (10.20.10). -/
noncomputable def ufAkPoly (k : ℕ) : UfPoly :=
  ∑ j ∈ Finset.range (2 * k + 1), C ((3 / 2) ^ j * airyV j) * X 1 ^ (3 * j) *
    Polynomial.aeval (X 2 : UfPoly) (debyeUPoly (2 * k - j))

/-- `16ψ = 5y⁴ + 4w²p²(1 − p²)(5p² − 1)`. -/
noncomputable def ufPsiPoly : UfPoly :=
  5 * X 1 ^ 4 + 4 * X 0 ^ 2 * (X 2 ^ 2 * (1 - X 2 ^ 2)) * (5 * X 2 ^ 2 - 1)

/-- `ψA_k − A_k″` (times 16 on `ψ`). -/
noncomputable def ufGPoly (k : ℕ) : UfPoly :=
  C (1 / 16) * ufPsiPoly * ufAkPoly k - ufDpoly (ufDpoly (ufAkPoly k))

theorem mk_aeval_X2 (f : Polynomial ℝ) :
    Ideal.Quotient.mk (Ideal.span {ufRel}) (Polynomial.aeval (X 2 : UfPoly) f) =
      Polynomial.aeval ufP f :=
  (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℝ (Ideal.span {ufRel})) (X 2 : UfPoly) f).symm

theorem mk_ufAkPoly (k : ℕ) : Ideal.Quotient.mk _ (ufAkPoly k) = ufAk k := by
  simp only [ufAkPoly, ufAk, map_sum, map_mul, map_pow, uf_mk_C]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mk_aeval_X2]; rfl

theorem mk_ufPsiPoly : Ideal.Quotient.mk _ ufPsiPoly = 5 * ufY ^ 4 + ufS := by
  simp only [ufPsiPoly, ufS, map_add, map_mul, map_pow, map_sub, map_one, map_ofNat]
  rfl

theorem UfWt.akPoly {c : ℤ} (hc : c ≤ 0) (k : ℕ) : UfWt c 0 (ufAkPoly k) :=
  UfWt.sum _ fun j _ => ((((UfWt.X1 (c := c)).pow (3 * j)).mono (L := 0) (by
    push_cast; nlinarith [j.cast_nonneg (α := ℤ)])).C_mul _).mul
      (UfWt.aeval_X2 hc _) |>.mono (by norm_num)

theorem UfWt.psiPoly : UfWt (-3) (-4) ufPsiPoly := by
  unfold ufPsiPoly
  have hp2 : UfWt (-3) (-6) (X 2 ^ 2) := by simpa using UfWt.X2.pow (c := -3) 2
  have h1 : UfWt (-3) 0 (1 - X 2 ^ 2) := UfWt.one'.sub (hp2.mono (by norm_num))
  have h2 : UfWt (-3) 0 (5 * X 2 ^ 2 - 1) :=
    ((UfWt.ofNat' 5).mul hp2 |>.mono (by norm_num)).sub UfWt.one'
  refine ((UfWt.ofNat' 5).mul (UfWt.X1.pow 4) |>.mono (by norm_num)).add ?_
  exact ((((UfWt.ofNat' 4).mul (UfWt.X0.pow 2)).mul (hp2.mul h1)).mul h2).mono (by norm_num)

/-- **As `ζ → −∞`**: `ψA_k − A_k″` has weight `−4` (size `|ζ|^{−2}`). -/
theorem UfWt.gPoly_neg (k : ℕ) : UfWt (-3) (-4) (ufGPoly k) := by
  have hA := UfWt.akPoly (c := -3) (by norm_num) k
  refine (((UfWt.psiPoly.C_mul _).mul hA).mono (by norm_num)).sub ?_
  exact (hA.dpoly.dpoly).mono (by norm_num)

theorem ufPi_ufPsiPoly : ufPi ufPsiPoly = 5 * X 1 ^ 4 := by
  simp [ufPsiPoly, ufPi, map_ofNat]

/-- **As `ζ → +∞`** (after `p = 1`): `ψA_k − A_k″` has weight `−4`. -/
theorem UfWt.gPoly_pos (k : ℕ) : UfWt 0 (-4) (ufPi (ufGPoly k)) := by
  have hA := (UfWt.akPoly (c := 0) le_rfl k).pi
  rw [ufGPoly, map_sub, map_mul, map_mul, ufPi_ufPsiPoly, ufPi_ufDpoly, ufPi_ufDpoly]
  have hC : UfWt 0 0 (ufPi (C (1 / 16))) := by simpa [ufPi] using UfWt.C' (c := 0) (1 / 16)
  refine ((hC.mul ((UfWt.ofNat' 5).mul (UfWt.X1.pow 4))).mul hA |>.mono (by norm_num)).sub ?_
  exact (hA.d0.d0).mono (by norm_num)

theorem UfWt.psiPoly_pos : UfWt 0 (-4) (ufPi ufPsiPoly) := by
  rw [ufPi_ufPsiPoly]
  exact ((UfWt.ofNat' 5).mul (UfWt.X1.pow 4)).mono (by norm_num)

end Azurite.DLMF
