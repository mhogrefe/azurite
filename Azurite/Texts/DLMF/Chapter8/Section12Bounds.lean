/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Coeff

@[expose] public section

/-!
# DLMF §8.12: the coefficients are bounded on `λ > 0`

Off `λ = 1` every `q_k` and `h_{k+1} = dq_k/dη` is a linear combination of monomials
`λ^a η^b μ^{−c}` (`a, c ≥ 0`, `b ∈ ℤ`, `μ = λ − 1`), since `d/dη` acts on the generators by
`dλ/dη = λη/μ`, `dη/dη = 1`, `dμ^{−1}/dη = −λη/μ³` (`dMon`, `hasDerivAt_evalMon`). The class of
monomials with weight `2a + b − 2c ≤ 0` and `a ≥ 1 ∨ b ≤ 0` (`Good`) is preserved by `d/dη` and
by division by `η`, and such a monomial is bounded on `(0, ½] ∪ [2, ∞)`: for `λ ≥ 2`,
`λ/4 ≤ η² ≤ 2λ` and `λ/2 ≤ μ ≤ λ`; for `λ ≤ ½`, `|μ| ≥ ½`, `η² ≥ 2(ln 2 − ½)`, and a positive
power of `η` comes with a factor `λ`, which beats any power of `ln(1/λ)`. On `[½, 2]` the
functions are continuous.

* `etaQ_bounded`, `etaH_bounded`: `q_k` and `h_{k+1}` are bounded on `(0, ∞)`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- A monomial `λ^a η^b μ^{−c}`, as `(a, b, c)`. -/
abbrev EMon := ℕ × ℤ × ℕ

/-- The value of a monomial. -/
noncomputable def evalMon (m : EMon) (l : ℂ) : ℂ :=
  l ^ m.1 * etaFun l ^ m.2.1 * (l - 1) ^ (-(m.2.2 : ℤ))

/-- The value of a linear combination of monomials. -/
noncomputable def evalE (p : List (ℂ × EMon)) (l : ℂ) : ℂ :=
  (p.map fun x => x.1 * evalMon x.2 l).sum

/-- `d/dη` of a monomial. -/
def dMon (m : EMon) : List (ℂ × EMon) :=
  (if m.1 = 0 then [] else [((m.1 : ℂ), (m.1, m.2.1 + 1, m.2.2 + 1))]) ++
    [((m.2.1 : ℂ), (m.1, m.2.1 - 1, m.2.2)), (-(m.2.2 : ℂ), (m.1 + 1, m.2.1 + 1, m.2.2 + 2))]

/-- `d/dη` of a linear combination. -/
def dE (p : List (ℂ × EMon)) : List (ℂ × EMon) :=
  p.flatMap fun x => (dMon x.2).map fun y => (x.1 * y.1, y.2)

/-- Division by `η`. -/
def shiftE (p : List (ℂ × EMon)) : List (ℂ × EMon) :=
  p.map fun x => (x.1, (x.2.1, x.2.2.1 - 1, x.2.2.2))

/-- The representation of `q_k` off `λ = 1`. -/
noncomputable def qRep : ℕ → List (ℂ × EMon)
  | 0 => [(1, (0, 0, 1)), (-1, (0, -1, 0))]
  | k + 1 => shiftE (dE (qRep k)) ++ [(-etaGam (k + 1), (0, -1, 0))]

/-- Weight `2a + b − 2c ≤ 0`, and a positive power of `η` only with a factor `λ`. -/
def Good (m : EMon) : Prop := 2 * (m.1 : ℤ) + m.2.1 ≤ 2 * m.2.2 ∧ (1 ≤ m.1 ∨ m.2.1 ≤ 0)

/-! ### Algebra of representations -/

theorem evalE_nil (l : ℂ) : evalE [] l = 0 := rfl

theorem evalE_cons (x : ℂ × EMon) (p : List (ℂ × EMon)) (l : ℂ) :
    evalE (x :: p) l = x.1 * evalMon x.2 l + evalE p l := by
  simp [evalE]

theorem evalE_append (p q : List (ℂ × EMon)) (l : ℂ) :
    evalE (p ++ q) l = evalE p l + evalE q l := by
  simp [evalE]

theorem evalE_map_mul (c : ℂ) (p : List (ℂ × EMon)) (l : ℂ) :
    evalE (p.map fun y => (c * y.1, y.2)) l = c * evalE p l := by
  induction p with
  | nil => simp [evalE]
  | cons x p ih =>
    rw [List.map_cons, evalE_cons, evalE_cons, ih]; ring

theorem evalE_dE (p : List (ℂ × EMon)) (l : ℂ) :
    evalE (dE p) l = (p.map fun x => x.1 * evalE (dMon x.2) l).sum := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [dE, List.flatMap_cons, evalE_append, evalE_map_mul, List.map_cons, List.sum_cons]
    rw [dE] at ih
    rw [ih]

theorem evalE_shiftE (p : List (ℂ × EMon)) {l : ℂ} (hη : etaFun l ≠ 0) :
    evalE (shiftE p) l = evalE p l / etaFun l := by
  induction p with
  | nil => simp [evalE, shiftE]
  | cons x p ih =>
    rw [shiftE, List.map_cons, evalE_cons, evalE_cons, ← shiftE, ih, evalMon, evalMon,
      zpow_sub_one₀ hη]
    ring

/-! ### Derivatives -/

/-- The points where all generators are regular: `λ ∈ etaDom'`, `λ ≠ 1`. -/
def etaReg : Set ℂ := {l | l ∈ etaDom' ∧ l ≠ 1}

theorem isOpen_etaReg : IsOpen etaReg :=
  isOpen_etaDom'.inter isOpen_compl_singleton

theorem zpow_neg_add_nat (x : ℂ) (hx : x ≠ 0) (c n : ℕ) :
    x ^ (-((c + n : ℕ) : ℤ)) = x ^ (-(c : ℤ)) * (x ^ n)⁻¹ := by
  rw [show (-((c + n : ℕ) : ℤ)) = -(c : ℤ) + -(n : ℤ) by push_cast; ring, zpow_add₀ hx]
  congr 1
  rw [zpow_neg, zpow_natCast]

theorem hasDerivAt_evalMon (m : EMon) {l : ℂ} (hl : l ∈ etaReg) :
    HasDerivAt (evalMon m) (deriv etaFun l * evalE (dMon m) l) l := by
  obtain ⟨⟨hd, hd'⟩, h1⟩ := hl
  have hl0 : l ≠ 0 := slitPlane_ne_zero hd.1
  have hη : etaFun l ≠ 0 := etaFun_ne_zero hd h1
  have hs : l - 1 ≠ 0 := sub_ne_zero.mpr h1
  obtain ⟨a, b, c⟩ := m
  have hA : HasDerivAt (fun w : ℂ => w ^ a) (a * l ^ (a - 1)) l := hasDerivAt_pow a l
  have hB : HasDerivAt (fun w => etaFun w ^ b) (b * etaFun l ^ (b - 1) * deriv etaFun l) l := by
    have := (hasDerivAt_zpow b (etaFun l) (Or.inl hη)).comp l (hasDerivAt_etaFun hd)
    exact this
  have hC : HasDerivAt (fun w : ℂ => (w - 1) ^ (-(c : ℤ)))
      (((-(c : ℤ) : ℤ) : ℂ) * (l - 1) ^ (-(c : ℤ) - 1) * 1) l := by
    have := (hasDerivAt_zpow (-(c : ℤ)) (l - 1) (Or.inl hs)).comp l
      ((hasDerivAt_id' (x := l)).sub_const 1)
    exact this
  have h := (hA.mul hB).mul hC
  unfold evalMon
  refine h.congr_deriv ?_
  have hd2 : deriv etaFun l = (l - 1) / (l * etaFun l) := deriv_etaFun_of_ne hd h1
  simp only [dMon, evalE, evalMon, Pi.mul_apply]
  rw [hd2]
  split_ifs with ha
  · subst ha
    simp only [List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      zpow_sub_one₀ hη, zpow_add_one₀ hη, zpow_sub_one₀ hs, zpow_neg_add_nat _ hs]
    generalize etaFun l ^ b = Y
    generalize (l - 1) ^ (-(c : ℤ)) = Z
    push_cast
    field_simp
    ring
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_sub_cancel, pow_succ,
      zpow_sub_one₀ hη, zpow_add_one₀ hη, zpow_sub_one₀ hs, zpow_neg_add_nat _ hs]
    generalize etaFun l ^ b = Y
    generalize (l - 1) ^ (-(c : ℤ)) = Z
    push_cast
    field_simp
    ring

theorem hasDerivAt_evalE (p : List (ℂ × EMon)) {l : ℂ} (hl : l ∈ etaReg) :
    HasDerivAt (evalE p) (deriv etaFun l * evalE (dE p) l) l := by
  induction p with
  | nil =>
    have : evalE [] = fun _ => (0 : ℂ) := funext fun w => rfl
    rw [this]
    convert hasDerivAt_const l (0 : ℂ) using 1
    simp [dE, evalE]
  | cons x p ih =>
    have h := ((hasDerivAt_evalMon x.2 hl).const_mul x.1).add ih
    have hfun : evalE (x :: p) = fun w => x.1 * evalMon x.2 w + evalE p w :=
      funext fun w => evalE_cons x p w
    rw [hfun]
    refine h.congr_deriv ?_
    have e1 : dE (x :: p) = (dMon x.2).map (fun y => (x.1 * y.1, y.2)) ++ dE p := by
      simp [dE]
    rw [e1, evalE_append, evalE_map_mul]
    ring

/-- On `etaReg`, `d/dη` of a represented function is represented by `dE`. -/
theorem etaD_evalE_of_eq {f : ℂ → ℂ} {p : List (ℂ × EMon)} {l : ℂ} (hl : l ∈ etaReg)
    (hf : ∀ w ∈ etaReg, f w = evalE p w) : etaD f l = evalE (dE p) l := by
  have hev : f =ᶠ[𝓝 l] evalE p := by
    filter_upwards [isOpen_etaReg.mem_nhds hl] with w hw using hf w hw
  rw [etaD, hev.deriv_eq, (hasDerivAt_evalE p hl).deriv,
    mul_div_cancel_left₀ _ hl.1.2]

theorem etaQ_eq_evalE : ∀ (k : ℕ) {l : ℂ}, l ∈ etaReg → etaQ k l = evalE (qRep k) l
  | 0, l, hl => by
    rw [show etaQ 0 l = etaC 0 l by simp [etaC, etaEps_zero], etaC_zero_eq hl.1 hl.2]
    simp [qRep, evalE, evalMon, zpow_neg]
    ring
  | k + 1, l, hl => by
    have hη := etaFun_ne_zero hl.1.1 hl.2
    rw [etaQ_of_ne (k + 1) hl.1 hl.2, qRep, evalE_append, evalE_shiftE _ hη]
    simp only [etaH]
    rw [etaD_evalE_of_eq hl fun _ hw => etaQ_eq_evalE k hw]
    simp [evalE, evalMon, zpow_neg]
    ring

theorem etaH_succ_eq_evalE (k : ℕ) {l : ℂ} (hl : l ∈ etaReg) :
    etaH (k + 1) l = evalE (dE (qRep k)) l :=
  etaD_evalE_of_eq hl fun _ hw => etaQ_eq_evalE k hw

/-! ### The class `Good` -/

def AllGood (p : List (ℂ × EMon)) : Prop := ∀ x ∈ p, Good x.2

theorem allGood_dMon {m : EMon} (hm : Good m) : AllGood (dMon m) := by
  obtain ⟨a, b, c⟩ := m
  obtain ⟨hw, hc⟩ := hm
  dsimp only at hw hc
  intro x hx
  simp only [dMon, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx | hx
  · split_ifs at hx with ha
    · simp at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨by dsimp only; push_cast at hw ⊢; omega, Or.inl (by dsimp only; omega)⟩
  · subst hx
    refine ⟨by dsimp only; omega, ?_⟩
    dsimp only
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · subst hx
    exact ⟨by dsimp only; push_cast at hw ⊢; omega, Or.inl (by dsimp only; omega)⟩

theorem allGood_dE {p : List (ℂ × EMon)} (hp : AllGood p) : AllGood (dE p) := by
  intro x hx
  simp only [dE, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  exact allGood_dMon (hp y hy) z hz

theorem allGood_shiftE {p : List (ℂ × EMon)} (hp : AllGood p) : AllGood (shiftE p) := by
  intro x hx
  simp only [shiftE, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hw, hc⟩ := hp y hy
  refine ⟨by dsimp only; omega, ?_⟩
  dsimp only
  rcases hc with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem allGood_qRep : ∀ k : ℕ, AllGood (qRep k)
  | 0 => by
    intro x hx
    simp only [qRep, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨by norm_num, Or.inr (by norm_num)⟩
  | k + 1 => by
    intro x hx
    simp only [qRep, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact allGood_shiftE (allGood_dE (allGood_qRep k)) x hx
    · exact ⟨by norm_num, Or.inr (by norm_num)⟩

/-! ### Real estimates -/

/-- For `λ ≥ 2`: `λ/4 ≤ η² ≤ 2λ`. -/
theorem etaSq_bounds_large {t : ℝ} (ht : 2 ≤ t) :
    t / 4 ≤ 2 * (t - 1 - Real.log t) ∧ 2 * (t - 1 - Real.log t) ≤ 2 * t := by
  have ht0 : 0 < t := by linarith
  have h1 : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div ht0.ne' two_ne_zero] at h1
  have h2 := Real.log_two_lt_d9
  have h3 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  constructor <;> nlinarith

/-- For `0 < λ ≤ ½`: `2(ln 2 − ½) ≤ η² ≤ 2 ln(1/λ)`. -/
theorem etaSq_bounds_small {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    2 * (Real.log 2 - 1 / 2) ≤ 2 * (t - 1 - Real.log t) ∧
      2 * (t - 1 - Real.log t) ≤ 2 * (-Real.log t) := by
  have h1 : Real.log (2 * t) ≤ 2 * t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul two_ne_zero ht.ne'] at h1
  constructor <;> nlinarith

theorem log_two_sub_half_pos : 0 < 2 * (Real.log 2 - 1 / 2) := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

/-- The core inequality for `λ ≥ 2`, with `s = η²`, `u = μ²`. -/
theorem monomial_sq_le_large {t s u : ℝ} (ht : 2 ≤ t) (hs1 : t / 4 ≤ s) (hs2 : s ≤ 2 * t)
    (hu : t ^ 2 / 4 ≤ u) {a c : ℕ} {b : ℤ} (hw : 2 * (a : ℤ) + b ≤ 2 * c) :
    t ^ (2 * a) * s ^ b * u ^ (-(c : ℤ)) ≤ 8 ^ b.natAbs * 4 ^ c := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have huc : u ^ (-(c : ℤ)) ≤ 4 ^ c / t ^ (2 * c) := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, pow_mul, ← div_le_iff₀' (by positivity : (0:ℝ) < 4 ^ c), ← div_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by norm_num)]; nlinarith) c
  rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
  · -- `b = n ≥ 0`
    have hsn : s ^ (n : ℤ) ≤ 2 ^ n * t ^ n := by
      rw [zpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ hs0.le hs2 n
    have hexp : t ^ (2 * a) * t ^ n ≤ t ^ (2 * c) := by
      rw [← pow_add]; exact pow_le_pow_right₀ ht1 (by omega)
    calc t ^ (2 * a) * s ^ (n : ℤ) * u ^ (-(c : ℤ))
        ≤ t ^ (2 * a) * (2 ^ n * t ^ n) * (4 ^ c / t ^ (2 * c)) := by gcongr
      _ = 2 ^ n * 4 ^ c * (t ^ (2 * a) * t ^ n / t ^ (2 * c)) := by ring
      _ ≤ 2 ^ n * 4 ^ c * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact hexp
      _ ≤ 8 ^ (n : ℤ).natAbs * 4 ^ c := by
          rw [Int.natAbs_natCast, mul_one]; gcongr; norm_num
  · -- `b = −n`
    have hsn : s ^ (-(n : ℤ)) ≤ 4 ^ n / t ^ n := by
      rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, ← div_le_iff₀' (by positivity : (0:ℝ) < 4 ^ n), ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hs1 n
    have hexp : t ^ (2 * a) ≤ t ^ n * t ^ (2 * c) := by
      rw [← pow_add]; exact pow_le_pow_right₀ ht1 (by omega)
    calc t ^ (2 * a) * s ^ (-(n : ℤ)) * u ^ (-(c : ℤ))
        ≤ t ^ (2 * a) * (4 ^ n / t ^ n) * (4 ^ c / t ^ (2 * c)) := by gcongr
      _ = 4 ^ n * 4 ^ c * (t ^ (2 * a) / (t ^ n * t ^ (2 * c))) := by ring
      _ ≤ 4 ^ n * 4 ^ c * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact hexp
      _ ≤ 8 ^ (-(n : ℤ)).natAbs * 4 ^ c := by
          rw [Int.natAbs_neg, Int.natAbs_natCast, mul_one]; gcongr; norm_num

/-- The core inequality for `λ ≤ ½`. -/
theorem monomial_sq_le_small {t s u : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hs1 : 2 * (Real.log 2 - 1 / 2) ≤ s) (hs2 : s ≤ 2 * (-Real.log t)) (hu : 1 / 4 ≤ u)
    {a c : ℕ} {b : ℤ} (hc : 1 ≤ a ∨ b ≤ 0) :
    t ^ (2 * a) * s ^ b * u ^ (-(c : ℤ)) ≤
      (2 ^ b.natAbs * b.natAbs.factorial + (2 * (Real.log 2 - 1 / 2))⁻¹ ^ b.natAbs) * 4 ^ c := by
  have h0 := log_two_sub_half_pos
  have hs0 : 0 < s := lt_of_lt_of_le h0 hs1
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have ht1 : t ≤ 1 := by linarith
  have huc : u ^ (-(c : ℤ)) ≤ 4 ^ c := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ hu0 (by norm_num)]; linarith) c
  have hta : t ^ (2 * a) ≤ 1 := pow_le_one₀ ht.le ht1
  set K := 2 * (Real.log 2 - 1 / 2) with hK
  rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zpow_zero, mul_one, Int.natAbs_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one]
      calc t ^ (2 * a) * u ^ (-(c : ℤ)) ≤ 1 * 4 ^ c := by gcongr
        _ ≤ (1 + 1) * 4 ^ c := by gcongr; norm_num
    · have ha : 1 ≤ a := by
        rcases hc with h | h
        · exact h
        · exfalso; omega
      set x := -Real.log t with hx
      have hx0 : 0 ≤ x := by rw [hx]; linarith [Real.log_nonpos ht.le ht1]
      have htx : t = Real.exp (-x) := by rw [hx, neg_neg, Real.exp_log ht]
      have hfac : x ^ n ≤ n.factorial * Real.exp x := by
        have := Real.pow_div_factorial_le_exp (x := x) hx0 n
        rw [div_le_iff₀ (by positivity)] at this; linarith
      have hta2 : t ^ (2 * a) ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by omega)
      have key : t ^ 2 * (2 * x) ^ n ≤ 2 ^ n * n.factorial := by
        rw [mul_pow, htx, ← Real.exp_natCast_mul]
        calc Real.exp (2 * -x) * (2 ^ n * x ^ n)
            ≤ Real.exp (2 * -x) * (2 ^ n * (n.factorial * Real.exp x)) := by gcongr
          _ = 2 ^ n * n.factorial * (Real.exp (2 * -x) * Real.exp x) := by ring
          _ ≤ 2 ^ n * n.factorial * 1 := by
              gcongr
              rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
          _ = 2 ^ n * n.factorial := mul_one _
      calc t ^ (2 * a) * s ^ (n : ℤ) * u ^ (-(c : ℤ))
          ≤ t ^ 2 * (2 * x) ^ n * 4 ^ c := by
            rw [zpow_natCast]; gcongr
      _ ≤ 2 ^ n * n.factorial * 4 ^ c := by gcongr
      _ ≤ (2 ^ (n : ℤ).natAbs * (n : ℤ).natAbs.factorial + K⁻¹ ^ (n : ℤ).natAbs) * 4 ^ c := by
          rw [Int.natAbs_natCast]; gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hsn : s ^ (-(n : ℤ)) ≤ K⁻¹ ^ n := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h0 hs1) n
    calc t ^ (2 * a) * s ^ (-(n : ℤ)) * u ^ (-(c : ℤ)) ≤ 1 * K⁻¹ ^ n * 4 ^ c := by gcongr
      _ ≤ (2 ^ (-(n : ℤ)).natAbs * (-(n : ℤ)).natAbs.factorial + K⁻¹ ^ (-(n : ℤ)).natAbs) *
            4 ^ c := by
          rw [Int.natAbs_neg, Int.natAbs_natCast, one_mul]; gcongr
          exact le_add_of_nonneg_left (by positivity)

theorem zpow_sq_comm (x : ℝ) (b : ℤ) : (x ^ b) ^ 2 = (x ^ 2) ^ b := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- `‖λ^a η^b μ^{−c}‖² = λ^{2a} (η²)^b (μ²)^{−c}` at real `λ > 0`. -/
theorem norm_evalMon_sq {t : ℝ} (ht : 0 < t) (e : ℝ) (he : etaFun t = e) (a c : ℕ) (b : ℤ) :
    ‖evalMon (a, b, c) t‖ ^ 2 = t ^ (2 * a) * (e ^ 2) ^ b * ((t - 1) ^ 2) ^ (-(c : ℤ)) := by
  rw [evalMon]
  dsimp only
  rw [he, norm_mul, norm_mul, norm_pow, norm_zpow, norm_zpow, Complex.norm_real,
    show ((t : ℂ) - 1) = ((t - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
    mul_pow, mul_pow, zpow_sq_comm, zpow_sq_comm, sq_abs, sq_abs, ← pow_mul, mul_comm a 2]

theorem good_bound {m : EMon} (hm : Good m) :
    ∃ C, ∀ t : ℝ, 0 < t → (t ≤ 1 / 2 ∨ 2 ≤ t) → ‖evalMon m t‖ ≤ C := by
  obtain ⟨a, b, c⟩ := m
  obtain ⟨hw, hc⟩ := hm
  dsimp only at hw hc
  set D := max ((8 : ℝ) ^ b.natAbs * 4 ^ c)
    ((2 ^ b.natAbs * b.natAbs.factorial + (2 * (Real.log 2 - 1 / 2))⁻¹ ^ b.natAbs) * 4 ^ c)
  refine ⟨Real.sqrt D, fun t ht hcase => ?_⟩
  obtain ⟨e, he, he2, -⟩ := dlmf_8_12_1 ht
  rw [Real.le_sqrt (norm_nonneg _) (le_max_of_le_left (by positivity)), norm_evalMon_sq ht e he, he2]
  rcases hcase with h | h
  · obtain ⟨hs1, hs2⟩ := etaSq_bounds_small ht h
    have hu : 1 / 4 ≤ (t - 1) ^ 2 := by nlinarith
    exact (monomial_sq_le_small ht h hs1 hs2 hu hc).trans (le_max_right _ _)
  · obtain ⟨hs1, hs2⟩ := etaSq_bounds_large h
    have hu : t ^ 2 / 4 ≤ (t - 1) ^ 2 := by nlinarith
    exact (monomial_sq_le_large h hs1 hs2 hu hw).trans (le_max_left _ _)

theorem allGood_bound {p : List (ℂ × EMon)} (hp : AllGood p) :
    ∃ C, ∀ t : ℝ, 0 < t → (t ≤ 1 / 2 ∨ 2 ≤ t) → ‖evalE p t‖ ≤ C := by
  induction p with
  | nil => exact ⟨0, fun t _ _ => by simp [evalE]⟩
  | cons x p ih =>
    obtain ⟨C₁, h₁⟩ := good_bound (hp x List.mem_cons_self)
    obtain ⟨C₂, h₂⟩ := ih fun y hy => hp y (List.mem_cons_of_mem _ hy)
    refine ⟨‖x.1‖ * C₁ + C₂, fun t ht hc => ?_⟩
    rw [evalE_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ (h₂ t ht hc))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h₁ t ht hc) (norm_nonneg _)

/-- A function holomorphic on `etaDom'` and represented by a good combination off `λ = 1` is
bounded on `(0, ∞)`. -/
theorem bounded_of_rep {f : ℂ → ℂ} {p : List (ℂ × EMon)} (hf : DifferentiableOn ℂ f etaDom')
    (hfp : ∀ l ∈ etaReg, f l = evalE p l) (hp : AllGood p) :
    ∃ M, ∀ t : ℝ, 0 < t → ‖f t‖ ≤ M := by
  obtain ⟨C, hC⟩ := allGood_bound hp
  have hcont : ContinuousOn (fun t : ℝ => f t) (Icc (1 / 2) 2) := by
    refine hf.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => ?_
    exact ofReal_mem_etaDom' (by linarith [ht.1])
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B C, fun t ht => ?_⟩
  by_cases hmid : t ∈ Icc (1 / 2 : ℝ) 2
  · exact (hB t hmid).trans (le_max_left _ _)
  · have hc : t ≤ 1 / 2 ∨ 2 ≤ t := by
      simp only [mem_Icc, not_and_or, not_le] at hmid
      rcases hmid with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    have hreg : (t : ℂ) ∈ etaReg := by
      refine ⟨ofReal_mem_etaDom' ht, fun h1 => ?_⟩
      have : t = 1 := by exact_mod_cast h1
      rcases hc with h | h <;> linarith
    rw [hfp _ hreg]
    exact (hC t ht hc).trans (le_max_right _ _)

/-- `q_k` is bounded on `λ > 0`. -/
theorem etaQ_bounded (k : ℕ) : ∃ M, ∀ t : ℝ, 0 < t → ‖etaQ k t‖ ≤ M :=
  bounded_of_rep (differentiableOn_etaQ k) (fun _ hl => etaQ_eq_evalE k hl) (allGood_qRep k)

/-- `h_{k+1} = dq_k/dη` is bounded on `λ > 0`. -/
theorem etaH_bounded (k : ℕ) : ∃ M, ∀ t : ℝ, 0 < t → ‖etaH (k + 1) t‖ ≤ M :=
  bounded_of_rep (differentiableOn_etaH (k + 1)) (fun _ hl => etaH_succ_eq_evalE k hl)
    (allGood_dE (allGood_qRep k))

end Azurite.DLMF
