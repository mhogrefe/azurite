/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ReciprocalGammaNear
public import Azurite.AzBigExpFloat.Equiv.NearRound
public import Azurite.Theory.Transcendental.GammaTaylor

@[expose] public section

/-!
# The complex gamma function next to the integers, by Taylor polynomials

Next to an integer `k`, for `z = k + x` with a short distance `x`, the parts of `Γ(z)` and `1/Γ(z)` are close to those of a rational
function of `x`, which can be floats; a bracket from `ln Γ` then needs as many bits as the distance, at the cost of a Stirling series.
Here the values are

`Γ(k + x) = N(x)/D(x) · Γ(1 + x)`, `1/Γ(k + x) = D(x)/N(x) · 1/Γ(1 + x)`, with `N(x) = (x + 1) ⋯ (x + k − 1)`, `D = 1` for `k ≥ 1` and
`N = 1`, `D(x) = x (x − 1) ⋯ (x + k)` for `k ≤ 0`,

and the last factor is its Maclaurin polynomial of degree `2` up to `2^12 |x|³`, and up to `2^14 |Im x| |x|²` in the imaginary part
(`CGamma.gamma_expansion`).  For `|x| ≤ 2^(−e)` all of this is evaluated in interval arithmetic at `p + 64` bits, and at `p + 4e + 64`
bits if that does not decide the rounding, which costs a few products; only the constants `γ` and `π` are needed, at `p + 64` bits, or
`p + e + 96` bits in a last attempt.

`gamTayOf` is the path for both functions, from the enclosures of `x`; it is tried in front of the loops (`gamTayOf_eq`), and gives
`none` if it does not decide.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-! ### Sizes -/

/-- The ends of the two parts. -/
def endsC (X : CEncl) : List AzBigExpFloat := [X.1.1, X.1.2, X.2.1, X.2.2]

/-- An exponent `m` with `|z| ≤ 2^m` for the numbers `z` in the box (`0` for the box of `0`). -/
def cMag (X : CEncl) : ℤ :=
  match (endsC X).filter fun e => !e.isZero with
  | [] => 0
  | e :: l => (maxExponent (e :: l)).toInt + 1

theorem abs_le_cMag {X : CEncl} {t : AzBigExpFloat} {tv : ℝ} (hm : t ∈ endsC X) (ht : t.toVal = some (tv : EReal)) :
    |tv| ≤ (2 : ℝ) ^ (cMag X - 1) := by
  by_cases h0 : t.isZero = true
  · have := (isZero_iff_toVal t).mp h0
    rw [ht] at this
    have : tv = 0 := by exact_mod_cast Option.some.inj this
    rw [this, abs_zero]; positivity
  · have hf : t ∈ (endsC X).filter fun e => !e.isZero := by simp [hm, h0]
    have hb := abs_lt_two_zpow_expOf ht
    unfold cMag
    split
    · next h => rw [h] at hf; simp at hf
    · next e l h =>
      rw [h] at hf
      have hle := (AzInt.le_iff_toInt_le _ _).mp (expOf_le_maxExponent t hf)
      rw [add_sub_cancel_right]
      exact hb.le.trans (zpow_le_zpow_right₀ (by norm_num) hle)

theorem norm_le_cMag {X : CEncl} {z : ℂ} (h : IsC X z) : ‖z‖ ≤ (2 : ℝ) ^ cMag X := by
  obtain ⟨⟨l, u, hl, hu, h1, h2⟩, ⟨l', u', hl', hu', h1', h2'⟩⟩ := h
  have a1 := abs_le.mp (abs_le_cMag (X := X) (by simp [endsC]) hl)
  have a2 := abs_le.mp (abs_le_cMag (X := X) (by simp [endsC]) hu)
  have a3 := abs_le.mp (abs_le_cMag (X := X) (by simp [endsC]) hl')
  have a4 := abs_le.mp (abs_le_cMag (X := X) (by simp [endsC]) hu')
  have e : (2 : ℝ) ^ cMag X = (2 : ℝ) ^ (cMag X - 1) + (2 : ℝ) ^ (cMag X - 1) := by
    rw [← two_mul, ← zpow_one_add₀ (by norm_num)]; congr 1; ring
  rw [e]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))

/-- `e` with `|z| ≤ 2^(−e)` for the numbers in a small box, `0` for the others. -/
def nearExpC (X : CEncl) : ℕ := (-cMag X).toNat

theorem norm_le_nearExpC {X : CEncl} {z : ℂ} (h : IsC X z) (he : 0 < nearExpC X) : ‖z‖ ≤ (1 / 2 : ℝ) ^ nearExpC X := by
  have e : cMag X = -(nearExpC X : ℤ) := by unfold nearExpC at he ⊢; omega
  have := norm_le_cMag h
  rwa [e, zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at this

/-! ### The Taylor polynomial -/

/-- `2^(−E)`. -/
def remF (E : ℤ) : AzBigExpFloat := one <<< AzInt.ofInt (-E)

theorem toVal_remF (E : ℤ) : (remF E).toVal = some (((2 : ℝ) ^ (-E) : ℝ) : EReal) := by
  unfold remF
  rw [toVal_shiftLeft_of_toVal toVal_one', AzInt.toInt_ofInt, one_mul]

theorem remF_isEncl0 (E : ℤ) : IsEncl0 (ptEncl (remF E)) ((2 : ℝ) ^ (-E)) :=
  ⟨_, _, toVal_remF E, toVal_remF E, by positivity, le_rfl, le_rfl⟩

/-- `a₁ x + a₂ x²` for real `a₁`, `a₂`, widened by `2^(−E₁)` in the real part and by `|Im x| 2^(−E₂)` in the imaginary one. -/
def tayBox0 (V : ℕ) (A₁ A₂ : Encl) (E₁ E₂ : ℤ) (X : CEncl) : CEncl :=
  (Encl.widen V (Encl.add V (enclMulAny V A₁ X.1)
      (enclMulAny V A₂ (Encl.sub V (enclMulAny V X.1 X.1) (enclMulAny V X.2 X.2)))) (ptEncl (remF E₁)),
    enclMulAny V X.2 (Encl.widen V (Encl.add V A₁ (enclMulAny V A₂ (Encl.add V X.1 X.1))) (ptEncl (remF E₂))))

theorem tayBox0_isC {V : ℕ} (hV : V ≠ 0) {A₁ A₂ : Encl} {a₁ a₂ : ℝ} (h1 : IsEncl A₁ a₁) (h2 : IsEncl A₂ a₂) {X : CEncl} {x : ℂ} (hx : IsC X x)
    {E₁ E₂ : ℤ} {F : ℂ} (hF : ‖F - CGamma.poly2 1 a₁ a₂ x‖ ≤ (2 : ℝ) ^ (-E₁))
    (hFi : |(F - CGamma.poly2 1 a₁ a₂ x).im| ≤ |x.im| * (2 : ℝ) ^ (-E₂)) : IsC (tayBox0 V A₁ A₂ E₁ E₂ X) (F - 1) := by
  have : NeZero V := ⟨hV⟩
  have hre : (CGamma.poly2 1 a₁ a₂ x).re = 1 + a₁ * x.re + a₂ * (x.re * x.re - x.im * x.im) := by
    unfold CGamma.poly2; simp [pow_two, Complex.mul_re]
  have him : (CGamma.poly2 1 a₁ a₂ x).im = x.im * (a₁ + a₂ * (x.re + x.re)) := by
    unfold CGamma.poly2; simp [pow_two, Complex.mul_im]; ring
  constructor
  · refine ((enclMulAny_spec h1 hx.1 hV).add
      (enclMulAny_spec h2 ((enclMulAny_spec hx.1 hx.1 hV).sub (enclMulAny_spec hx.2 hx.2 hV)) hV)).widen (remF_isEncl0 E₁) ?_
    have e : (F - 1).re - (a₁ * x.re + a₂ * (x.re * x.re - x.im * x.im)) = (F - CGamma.poly2 1 a₁ a₂ x).re := by
      rw [Complex.sub_re, Complex.sub_re, hre, Complex.one_re]; ring
    rw [e]
    exact (Complex.abs_re_le_norm _).trans hF
  · rw [Complex.sub_im, him] at hFi
    rw [Complex.sub_im, Complex.one_im, sub_zero]
    have hin := h1.add (w := V) (enclMulAny_spec h2 (hx.1.add (w := V) hx.1) hV)
    by_cases h0 : x.im = 0
    · rw [h0, abs_zero, zero_mul, zero_mul, sub_zero] at hFi
      have hF0 : F.im = x.im * (a₁ + a₂ * (x.re + x.re)) := by rw [h0, zero_mul]; exact abs_eq_zero.mp (le_antisymm hFi (abs_nonneg _))
      rw [hF0]
      exact enclMulAny_spec hx.2 (hin.widen (remF_isEncl0 E₂) (by rw [sub_self, abs_zero]; positivity)) hV
    · have e : F.im = x.im * (F.im / x.im) := by field_simp
      rw [e]
      refine enclMulAny_spec hx.2 (hin.widen (remF_isEncl0 E₂) ?_) hV
      have hp : 0 < |x.im| := abs_pos.mpr h0
      have e2 : F.im / x.im - (a₁ + a₂ * (x.re + x.re)) = (F.im - x.im * (a₁ + a₂ * (x.re + x.re))) / x.im := by field_simp
      rw [e2, abs_div, div_le_iff₀ hp, mul_comm _ |x.im|]
      exact hFi

/-- `1 + a₁ x + a₂ x²` with the errors of `tayBox0`. -/
def tayBox (V : ℕ) (A₁ A₂ : Encl) (E₁ E₂ : ℤ) (X : CEncl) : CEncl :=
  (Encl.add V (ptEncl one) (tayBox0 V A₁ A₂ E₁ E₂ X).1, (tayBox0 V A₁ A₂ E₁ E₂ X).2)

/-- From an enclosure of `F − 1`. -/
theorem addOne_isC {V : ℕ} (hV : V ≠ 0) {q : CEncl} {F : ℂ} (h : IsC q (F - 1)) : IsC (Encl.add V (ptEncl one) q.1, q.2) F := by
  have : NeZero V := ⟨hV⟩
  have h1 := (ptEncl_spec toVal_one').add (w := V) h.1
  have h2 := h.2
  rw [Complex.sub_re, Complex.one_re, add_sub_cancel] at h1
  rw [Complex.sub_im, Complex.one_im, sub_zero] at h2
  exact ⟨h1, h2⟩

theorem tayBox_isC {V : ℕ} (hV : V ≠ 0) {A₁ A₂ : Encl} {a₁ a₂ : ℝ} (h1 : IsEncl A₁ a₁) (h2 : IsEncl A₂ a₂) {X : CEncl} {x : ℂ} (hx : IsC X x)
    {E₁ E₂ : ℤ} {F : ℂ} (hF : ‖F - CGamma.poly2 1 a₁ a₂ x‖ ≤ (2 : ℝ) ^ (-E₁))
    (hFi : |(F - CGamma.poly2 1 a₁ a₂ x).im| ≤ |x.im| * (2 : ℝ) ^ (-E₂)) : IsC (tayBox V A₁ A₂ E₁ E₂ X) F :=
  addOne_isC hV (tayBox0_isC hV h1 h2 hx hF hFi)

/-- The first coefficient for `Γ(1 + x)` or its reciprocal. -/
def gTay1E (recip : Bool) (W : ℕ) : Encl := if recip then gammaE W else negE (gammaE W)

/-- The second one. -/
def gTay2E (recip : Bool) (W : ℕ) : Encl :=
  if recip then c3E W
  else addE W (enclMulAny W (ptEncl halfF) (enclMulAny W (gammaE W) (gammaE W)))
    (divE W (enclMulAny W (Encl.pi W) (Encl.pi W)) (Encl.exact (ofAzNat (AzNat.ofNat 12))))

theorem gTay1E_spec (recip : Bool) {W : ℕ} (hW : 64 ≤ W) : IsEncl (gTay1E recip W) (CGamma.gTay1 recip) := by
  cases recip
  · exact isEncl_neg (gammaE_spec hW)
  · exact gammaE_spec hW

theorem gTay2E_spec (recip : Bool) {W : ℕ} (hW : 64 ≤ W) : IsEncl (gTay2E recip W) (CGamma.gTay2 recip) := by
  cases recip
  · have hw0 : W ≠ 0 := by omega
    have hg := gammaE_spec hW
    have hπ := (enclosesPos_pi hW).encloses0.encloses
    have h := addE_isEncl hW (enclMulAny_spec (ptEncl_spec toVal_halfF) (enclMulAny_spec hg hg hw0) hw0)
      (divEncl_isEncl (A := fun _ => enclMulAny W (Encl.pi W) (Encl.pi W)) (B := fun _ => Encl.exact (ofAzNat (AzNat.ofNat 12))) hW
        (enclMulAny_spec hπ hπ hw0) (isEnclPos_exact (toVal_ofAzNat_ofNat 12) (by norm_num)))
    have e : CGamma.gTay2 false = 1 / 2 * (Real.eulerMascheroniConstant * Real.eulerMascheroniConstant) + Real.pi * Real.pi / ((12 : ℕ) : ℝ) := by
      unfold CGamma.gTay2; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
    rw [e]; exact h
  · have e : CGamma.gTay2 true = CGamma.recipC3 := by
      unfold CGamma.gTay2 CGamma.recipC3; simp only [↓reduceIte]; ring
    rw [e]; exact c3E_spec hW

/-! ### The rational factor -/

/-- A natural number. -/
def natC (n : ℕ) : CEncl := (ptEncl (ofAzNat (AzNat.ofNat n)), ptEncl zero)

theorem natC_isC (n : ℕ) : IsC (natC n) n :=
  ⟨by rw [Complex.natCast_re]; exact ptEncl_spec (toVal_ofAzNat_ofNat n), by rw [Complex.natCast_im]; exact ptEncl_spec toVal_zero_real⟩

theorem oneC_isC : IsC (natC 1) 1 := by simpa using natC_isC 1

/-- `(x + 1) ⋯ (x + m)`. -/
def upBox (V : ℕ) (X : CEncl) : ℕ → CEncl
  | 0 => natC 1
  | m + 1 => cMul V (upBox V X m) (cAdd V X (natC (m + 1)))

/-- `x (x − 1) ⋯ (x − m + 1)`. -/
def dnBox (V : ℕ) (X : CEncl) : ℕ → CEncl
  | 0 => natC 1
  | m + 1 => cMul V (dnBox V X m) (cSub V X (natC m))

theorem upBox_isC {V : ℕ} (hV : V ≠ 0) {X : CEncl} {x : ℂ} (hx : IsC X x) (m : ℕ) : IsC (upBox V X m) (∏ j ∈ range m, (x + (j + 1))) := by
  induction m with
  | zero => exact oneC_isC
  | succ m ih =>
    rw [prod_range_succ]
    have := cMul_isC hV ih (cAdd_isC hV hx (natC_isC (m + 1)))
    push_cast at this; exact this

theorem dnBox_isC {V : ℕ} (hV : V ≠ 0) {X : CEncl} {x : ℂ} (hx : IsC X x) (m : ℕ) : IsC (dnBox V X m) (∏ j ∈ range m, (x - j)) := by
  induction m with
  | zero => exact oneC_isC
  | succ m ih => rw [prod_range_succ]; exact cMul_isC hV ih (cSub_isC hV hx (natC_isC m))

/-- `N`. -/
noncomputable def numC (k : ℤ) (x : ℂ) : ℂ := if 1 ≤ k then ∏ j ∈ range (k - 1).toNat, (x + (j + 1)) else 1
/-- `D`. -/
noncomputable def denC (k : ℤ) (x : ℂ) : ℂ := if 1 ≤ k then 1 else ∏ j ∈ range ((-k).toNat + 1), (x - j)

/-- The enclosure of `N`. -/
def numBox (V : ℕ) (k : ℤ) (X : CEncl) : CEncl := if 1 ≤ k then upBox V X (k - 1).toNat else natC 1
/-- The enclosure of `D`. -/
def denBox (V : ℕ) (k : ℤ) (X : CEncl) : CEncl := if 1 ≤ k then natC 1 else dnBox V X ((-k).toNat + 1)

theorem numBox_isC {V : ℕ} (hV : V ≠ 0) (k : ℤ) {X : CEncl} {x : ℂ} (hx : IsC X x) : IsC (numBox V k X) (numC k x) := by
  unfold numBox numC; split_ifs
  · exact upBox_isC hV hx _
  · exact oneC_isC

theorem denBox_isC {V : ℕ} (hV : V ≠ 0) (k : ℤ) {X : CEncl} {x : ℂ} (hx : IsC X x) : IsC (denBox V k X) (denC k x) := by
  unfold denBox denC; split_ifs
  · exact oneC_isC
  · exact dnBox_isC hV hx _

/-- **`N(x)/Γ(k + x) = D(x)/Γ(1 + x)`.** -/
theorem recip_gamma_split (k : ℤ) (x : ℂ) : numC k x * (Complex.Gamma (k + x))⁻¹ = denC k x * (Complex.Gamma (1 + x))⁻¹ := by
  unfold numC denC
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨(k - 1).toNat, by omega⟩
    have := CGamma.recip_gamma_add_nat m x
    rw [show (k - 1).toNat = m by omega, one_mul, hm, show (((m : ℤ) + 1 : ℤ) : ℂ) + x = 1 + m + x by push_cast; ring]
    exact this
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have := CGamma.recip_gamma_sub_nat m x
    rw [show (-k).toNat = m by omega, one_mul, hm, show ((-(m : ℤ) : ℤ) : ℂ) + x = x - m by push_cast; ring, this, prod_range_succ']
    unfold CGamma.recipS
    push_cast; ring

/-! ### The path -/

/-- The enclosure of `Γ(k + x)` (`recip = false`) or its reciprocal, for `|x| ≤ 2^(−e)`, at `V` bits with the constants at `W`. -/
def gamTayBox (recip : Bool) (k : ℤ) (X : CEncl) (e V W : ℕ) : Option CEncl :=
  let N := if recip then denBox V k X else numBox V k X
  let D := if recip then numBox V k X else denBox V k X
  if lt zero (cNorm V D).1 then
    some (cDiv V (cMul V N (tayBox V (gTay1E recip W) (gTay2E recip W) (3 * e - 12) (2 * e - 14) X)) D)
  else none

theorem gamTayBox_isC {recip : Bool} {k : ℤ} {X : CEncl} {x : ℂ} (hx : IsC X x) {e V W : ℕ} (hV : V ≠ 0) (hW : 64 ≤ W) (he : 5 ≤ e)
    (hxe : ‖x‖ ≤ (1 / 2 : ℝ) ^ e) {q : CEncl} (h : gamTayBox recip k X e V W = some q) :
    IsC q (if recip then (Complex.Gamma (k + x))⁻¹ else Complex.Gamma (k + x)) := by
  have hT : IsC (tayBox V (gTay1E recip W) (gTay2E recip W) (3 * e - 12) (2 * e - 14) X) (CGamma.gTayF recip x) := by
    have h32 : ‖x‖ ≤ 1 / 32 := hxe.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) he).trans (by norm_num))
    obtain ⟨g1, g2⟩ := CGamma.gamma_expansion recip h32
    have e1 : (2 : ℝ) ^ (-(3 * (e : ℤ) - 12)) = 4096 * ((1 / 2 : ℝ) ^ e) ^ 3 := by
      rw [show -(3 * (e : ℤ) - 12) = 12 + -((e * 3 : ℕ) : ℤ) by push_cast; ring, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, ← pow_mul, one_div, inv_pow]
      norm_num
    have e2 : (2 : ℝ) ^ (-(2 * (e : ℤ) - 14)) = 16384 * ((1 / 2 : ℝ) ^ e) ^ 2 := by
      rw [show -(2 * (e : ℤ) - 14) = 14 + -((e * 2 : ℕ) : ℤ) by push_cast; ring, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, ← pow_mul, one_div, inv_pow]
      norm_num
    have p3 := pow_le_pow_left₀ (norm_nonneg x) hxe 3
    have p2 := pow_le_pow_left₀ (norm_nonneg x) hxe 2
    refine tayBox_isC hV (gTay1E_spec recip hW) (gTay2E_spec recip hW) hx (g1.trans ?_) (g2.trans ?_)
    · rw [e1]; nlinarith [pow_nonneg (norm_nonneg x) 3]
    · rw [e2, mul_comm 9216, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      nlinarith [pow_nonneg (norm_nonneg x) 2]
  have hs := recip_gamma_split k x
  cases recip with
  | true =>
    unfold gamTayBox at h
    simp only [↓reduceIte] at h hT ⊢
    split_ifs at h with hpos
    rw [Option.some.injEq] at h
    subst h
    have hN := numBox_isC hV k hx
    have hN0 : numC k x ≠ 0 := Complex.normSq_pos.mp (pos_of_isEnclPos (isEnclPos_of_lt' (cNorm_isEncl hV hN) hpos))
    have := cDiv_isC hV (cMul_isC hV (denBox_isC hV k hx) hT) hN hpos
    have e : (Complex.Gamma (k + x))⁻¹ = denC k x * CGamma.gTayF true x / numC k x := by
      rw [eq_div_iff hN0, mul_comm, hs]; simp [CGamma.gTayF]
    rw [e]; exact this
  | false =>
    unfold gamTayBox at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h hT ⊢
    split_ifs at h with hpos
    rw [Option.some.injEq] at h
    subst h
    have hD := denBox_isC hV k hx
    have hD0 : denC k x ≠ 0 := Complex.normSq_pos.mp (pos_of_isEnclPos (isEnclPos_of_lt' (cNorm_isEncl hV hD) hpos))
    have := cDiv_isC hV (cMul_isC hV (numBox_isC hV k hx) hT) hD hpos
    have hG1 : Complex.Gamma (1 + x) ≠ 0 := by
      have hx8 : ‖x‖ ≤ 1 / 8 := hxe.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ e)).trans (by norm_num))
      exact Complex.Gamma_ne_zero (DLMF.not_mem_gammaPoles.mp (CGamma.not_pole_of_dist (by norm_num : (0 : ℝ) < 7 / 8) (CGamma.one_add_dist hx8)))
    have hR0 : (Complex.Gamma (k + x))⁻¹ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hs
      exact mul_ne_zero hD0 (inv_ne_zero hG1) hs.symm
    have hG0 : Complex.Gamma (k + x) ≠ 0 := fun h0 => hR0 (by rw [h0, inv_zero])
    have e : Complex.Gamma (k + x) = numC k x * CGamma.gTayF false x / denC k x := by
      rw [eq_div_iff hD0]; simp only [CGamma.gTayF, Bool.false_eq_true, ↓reduceIte]
      field_simp at hs; linear_combination -hs
    rw [e]; exact this

/-- The rounding of a part of the number in a box, if the box decides it. -/
def roundBox? (im : Bool) (q : CEncl) (V p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let A := listApprox [] (fun _ => CEncl.part im q) V
  roundingPossible A.1 A.2 p mode

theorem roundBox?_eq {im : Bool} {q : CEncl} {z : ℂ} (h : IsC q z) {V : ℕ} (hV : 64 ≤ V) (p : ℕ) [NeZero p] (mode : RoundingMode)
    {r : AzBigExpFloat × Ordering} (hr : roundBox? im q V p mode = some r) : r = roundVal p mode (some ((partC im z : ℝ) : EReal)) := by
  have hE : IsEncl (CEncl.part im q) (partC im z) := by
    cases im
    · exact h.1
    · exact h.2
  obtain ⟨lv, hv, h1, h2, h3, h4⟩ := isBracket_listApprox_nil (A := fun _ => CEncl.part im q) hV hE
  exact roundingPossible_eq' p mode h1 h2 h3.le h4 (Or.inl fun h5 => absurd h5 h3.ne) hr

/-- One attempt: the rounding of the box at `V` bits with the constants at `W`. -/
def gamTayTry (recip im : Bool) (k : ℤ) (X : ℕ → CEncl) (e V W p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (gamTayBox recip k (X V) e V W).bind fun q => roundBox? im q V p mode

/-- **A part of `Γ(k + x)` or `1/Γ(k + x)`** next to the integer `k`, from the enclosures of `x`; `none` if `x` is not small enough
(or tiny beyond reason), or if the rounding is not decided.  The first attempt, at `p + 64` bits, decides unless the value is next to a
rounding boundary. -/
def gamTayOf (recip im : Bool) (k : ℤ) (X : ℕ → CEncl) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let e := nearExpC (X 64)
  if k.natAbs ≤ 4096 ∧ 16 ≤ e ∧ e ≤ 131072 ∧ p + 32 ≤ 3 * e then
    orTry (gamTayTry recip im k X e (p + 64) (p + 64) p mode) fun _ =>
      orTry (gamTayTry recip im k X e (p + 4 * e + 64) (p + 64) p mode) fun _ => gamTayTry recip im k X e (p + 4 * e + 64) (p + e + 96) p mode
  else none

theorem gamTayOf_eq {recip im : Bool} {k : ℤ} {X : ℕ → CEncl} {x : ℂ} (hX : ∀ V, 64 ≤ V → IsC (X V) x) {p : ℕ} [NeZero p] {mode : RoundingMode}
    {r : AzBigExpFloat × Ordering} (h : gamTayOf recip im k X p mode = some r) :
    r = roundVal p mode (some ((partC im (if recip then (Complex.Gamma (k + x))⁻¹ else Complex.Gamma (k + x)) : ℝ) : EReal)) := by
  unfold gamTayOf at h
  dsimp only at h
  split_ifs at h with hc
  have hxe := norm_le_nearExpC (hX 64 le_rfl) (by omega)
  have key : ∀ V W, 64 ≤ V → 64 ≤ W → ∀ r, gamTayTry recip im k X (nearExpC (X 64)) V W p mode = some r →
      r = roundVal p mode (some ((partC im (if recip then (Complex.Gamma (k + x))⁻¹ else Complex.Gamma (k + x)) : ℝ) : EReal)) :=
    fun V W hV hW r hr => by
      obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp hr
      exact roundBox?_eq (gamTayBox_isC (hX _ hV) (by omega) hW (by omega) hxe hq) hV p mode hr
  exact orTry_eq (key _ _ (by omega) (by omega))
    (fun r => orTry_eq (key _ _ (by omega) (by omega)) (fun r => key _ _ (by omega) (by omega) r)) h

/-! ### Floats -/

/-- `x = k + d` for an integer `k` next to a float `x` and the exact `d`; `none` for a large `x`. -/
def splitF (x : AzBigExpFloat) : Option (AzInt × AzBigExpFloat) :=
  if x.isZero || !(expOf x).sign then some (0, x)
  else if (expOf x).abs.toNat ≤ 13 then
    let k := if isInteger x then truncToAzInt x else cgamNearInt x
    some (k, exactAdd x (-(ofAzInt k)))
  else none

theorem toVal_exactAdd_real' {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) :
    (exactAdd x y).toVal = some ((xv + yv : ℝ) : EReal) := by
  rw [toVal_exactAdd (isFinite_of_toVal_coe hx) (isFinite_of_toVal_coe hy), fval_of_toVal_coe hx, fval_of_toVal_coe hy]

theorem splitF_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) {k : AzInt} {d : AzBigExpFloat} (h : splitF x = some (k, d)) :
    ∃ dv : ℝ, d.toVal = some (dv : EReal) ∧ xv = k.toInt + dv := by
  unfold splitF at h
  split_ifs at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨xv, hx, by simp⟩
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, toVal_exactAdd_real' hx (toVal_neg_of_coe (toVal_ofAzInt _)), by ring⟩

/-- **`gamTayOf` for the float `a + ib`**, next to an integer other than `0` (next to `0`, `GammaNear.lean` has brackets without a bound
for the exponents). -/
def gamTay? (recip im : Bool) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (splitF a).bind fun t => if t.1 = 0 then none else gamTayOf recip im t.1.toInt (fun _ => (ptEncl t.2, ptEncl b)) p mode

theorem gamTay?_eq {recip im : Bool} {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering} (h : gamTay? recip im a b p mode = some r) :
    r = roundVal p mode (some ((partC im (if recip then (Complex.Gamma ⟨av, bv⟩)⁻¹ else Complex.Gamma ⟨av, bv⟩) : ℝ) : EReal)) := by
  obtain ⟨⟨k, d⟩, hk, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  obtain ⟨dv, hd, e⟩ := splitF_spec ha hk
  have := gamTayOf_eq (x := ⟨dv, bv⟩) (fun V _ => ⟨ptEncl_spec hd, ptEncl_spec hb⟩) h
  have e2 : ((k.toInt : ℤ) : ℂ) + ⟨dv, bv⟩ = ⟨av, bv⟩ := by apply Complex.ext <;> simp [e]
  rwa [e2] at this

end Azurite.AzBigExpFloat
