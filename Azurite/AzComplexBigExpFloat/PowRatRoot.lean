/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowRatExact
public import Azurite.AzGaussianInt.Equiv.Pow

@[expose] public section

/-!
# The principal `n`-th root of a Gaussian rational in `ℚ(i)`

`gaussRoot? z n` is the principal `n`-th root of `z ≠ 0`, if it is in `ℚ(i)` (`gaussRoot?_some`, `gaussRoot?_none`).  For
`z = N / D` the number `D z^(1/n)` is then a Gaussian integer.  Its parts are enclosed in intervals that are shorter than
`1/(2n)`, so there is at most one candidate `g`.  If `g ^ n = D ^ (n − 1) N`, then `g = D z^(1/n)`, since other `n`-th roots
are not that close.
-/

namespace Azurite

open AzBigExpFloat AzComplexBigExpFloat Filter Topology

/-! ### Enclosures -/

/-- The enclosures of `ln D`. -/
def lnDenEncl (z : AzGaussianRat) : ℕ → Encl := lnAbsEncl (ofAzNat z.den) .zero

/-- The enclosures of `ln |D z|`. -/
def lnNumEncl (z : AzGaussianRat) : ℕ → Encl := lnAbsEncl (ofAzInt z.num.re) (ofAzInt z.num.im)

/-- The enclosures of `ln |z|`. -/
def lnRatEncl (z : AzGaussianRat) : ℕ → Encl := linEncl .one (-.one) .one (lnNumEncl z) (lnDenEncl z)

/-- The enclosures of `arg z`. -/
def argRatEncl (z : AzGaussianRat) : ℕ → Encl := argEncl (ofAzInt z.num.re) (ofAzInt z.num.im)

section

variable {z : AzGaussianRat}

theorem num_eq_mul (z : AzGaussianRat) : (⟨fval (ofAzInt z.num.re), fval (ofAzInt z.num.im)⟩ : ℂ)
    = ((z.den.toNat : ℝ) : ℂ) * z.toComplex := by
  have h := toComplex_num z
  rw [mul_comm] at h
  rw [← h, toComplex_ofAzGaussianInt, fval_of_toVal_coe (toVal_ofAzInt _), fval_of_toVal_coe (toVal_ofAzInt _)]

theorem num_ne_zero (h0 : z.toComplex ≠ 0) : fval (ofAzInt z.num.re) ≠ 0 ∨ fval (ofAzInt z.num.im) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := num_eq_mul z
  rw [h.1, h.2] at h1
  have h2 : ((z.den.toNat : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (den_pos z).ne'
  exact mul_ne_zero h2 h0 (h1.symm.trans (by apply Complex.ext <;> simp))

theorem lnDenEncl_eCv (z : AzGaussianRat) : ECv (lnDenEncl z) (Real.log z.den.toNat) := by
  have hv := toVal_ofAzNat z.den
  have h := lnAbsEncl_eCv (isFinite_of_toVal_coe hv) (b := .zero) rfl
    (Or.inl (by rw [fval_of_toVal_coe hv]; exact (den_pos z).ne'))
  have e : ‖(⟨fval (ofAzNat z.den), fval .zero⟩ : ℂ)‖ = z.den.toNat := by
    have : (⟨fval (ofAzNat z.den), fval .zero⟩ : ℂ) = ((z.den.toNat : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [fval_of_toVal_coe hv]
      · simp [show fval .zero = 0 from rfl]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (den_pos z).le]
  rwa [e] at h

theorem lnNumEncl_eCv (h0 : z.toComplex ≠ 0) :
    ECv (lnNumEncl z) (Real.log z.den.toNat + Real.log ‖z.toComplex‖) := by
  have h := lnAbsEncl_eCv (isFinite_of_toVal_coe (toVal_ofAzInt z.num.re))
    (isFinite_of_toVal_coe (toVal_ofAzInt z.num.im)) (num_ne_zero h0)
  rwa [num_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (den_pos z).le,
    Real.log_mul (den_pos z).ne' (norm_ne_zero_iff.mpr h0)] at h

theorem lnRatEncl_eCv (h0 : z.toComplex ≠ 0) : ECv (lnRatEncl z) (Real.log ‖z.toComplex‖) := by
  have h := ECv.lin toVal_one' (toVal_neg_of_coe toVal_one') toVal_one' one_pos (lnNumEncl_eCv h0) (lnDenEncl_eCv z)
  unfold lnRatEncl
  convert h using 1
  ring

theorem argRatEncl_eCv (h0 : z.toComplex ≠ 0) : ECv (argRatEncl z) (Complex.arg z.toComplex) := by
  have h := argEncl_eCv (isFinite_of_toVal_coe (toVal_ofAzInt z.num.re))
    (isFinite_of_toVal_coe (toVal_ofAzInt z.num.im)) (num_ne_zero h0)
  rwa [num_eq_mul, Complex.arg_ofReal_mul (den_pos z) _] at h

/-- The enclosures of the parts of `D z^(1/n)`. -/
def rootEncl (sn : Bool) (z : AzGaussianRat) (n : ℕ) : ℕ → Encl :=
  let d := ofAzNat (AzNat.ofNat n)
  expTrigEncl sn (linEncl .one (ofAzNat (AzNat.ofNat (n - 1))) d (lnNumEncl z) (lnDenEncl z))
    (linEncl .one .zero d (argRatEncl z) (argRatEncl z))

/-- `D z^(1/n)`. -/
noncomputable def rootVal (z : AzGaussianRat) (n : ℕ) : ℂ :=
  ((z.den.toNat : ℝ) : ℂ) * z.toComplex ^ ((n : ℕ) : ℂ)⁻¹

theorem rootEncl_eCv (sn : Bool) (h0 : z.toComplex ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ECv (rootEncl sn z n) (partOf sn (rootVal z n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hD := den_pos z
  have hd := toVal_ofAzNat (AzNat.ofNat n)
  have hd1 := toVal_ofAzNat (AzNat.ofNat (n - 1))
  rw [AzNat.toNat_ofNat] at hd hd1
  have hz0 : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]
  have hA := argRatEncl_eCv h0
  have h := expTrigEncl_eCv sn (ECv.lin toVal_one' hd1 hd hn' (lnNumEncl_eCv h0) (lnDenEncl_eCv z))
    (ECv.lin toVal_one' hz0 hd hn' hA hA)
  unfold rootEncl
  convert h using 1
  unfold rootVal
  have hp : partOf sn (((z.den.toNat : ℝ) : ℂ) * z.toComplex ^ ((n : ℕ) : ℂ)⁻¹)
      = z.den.toNat * partOf sn (z.toComplex ^ ((n : ℕ) : ℂ)⁻¹) := by
    unfold partOf; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; cases sn <;> rfl
  have e : z.toComplex ^ ((n : ℕ) : ℂ)⁻¹
      = Complex.exp (⟨Real.log ‖z.toComplex‖ / n, Complex.arg z.toComplex / n⟩ : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero h0]
    congr 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    apply Complex.ext
    · rw [Complex.re_mul_ofReal, Complex.log_re]; rfl
    · rw [Complex.im_mul_ofReal, Complex.log_im]; rfl
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (Nat.pos_of_ne_zero hn)]; simp
  rw [hp, e, partOf_exp, ← mul_assoc]
  unfold cosSin
  have e1 : (1 * (Real.log z.den.toNat + Real.log ‖z.toComplex‖) + ((n - 1 : ℕ) : ℝ) * Real.log z.den.toNat) / n
      = Real.log z.den.toNat + Real.log ‖z.toComplex‖ / n := by
    rw [hn1]; field_simp; ring
  rw [e1, Real.exp_add, Real.exp_log hD, zero_mul, add_zero, one_mul]

/-! ### The rectangle -/

/-- The two enclosures at the working precision `w`, if they are shorter than `2^(−V)`. -/
def rootBoxAt (z : AzGaussianRat) (n V w : ℕ) : Option (Encl × Encl) :=
  let a := rootEncl false z n w
  let b := rootEncl true z n w
  if psiZeroNarrow a (2 * V) && psiZeroNarrow b (2 * V) then some (a, b) else none

theorem rootBoxAt_exists (h0 : z.toComplex ≠ 0) {n : ℕ} (hn : n ≠ 0) (V w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (rootBoxAt z n V (w₀ * 2 ^ f)).isSome = true := by
  obtain ⟨δ, hδ, h1⟩ := rootEncl_eCv false h0 hn
  obtain ⟨ε, hε, h2⟩ := rootEncl_eCv true h0 hn
  have hp : (0 : ℝ) < (1 / 2) ^ (V + 1) := by positivity
  have ev := ((hδ.eventually (gt_mem_nhds hp)).and (hε.eventually (gt_mem_nhds hp))).and (eventually_ge_atTop 64)
  have ht : Tendsto (fun f : ℕ => w₀ * 2 ^ f) atTop atTop :=
    tendsto_atTop_mono (fun f => Nat.le_mul_of_pos_left _ hw₀) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨f, ⟨h3, h4⟩, h5⟩ := (ht.eventually ev).exists
  refine ⟨f, ?_⟩
  obtain ⟨a, b, c, d, e, g, i⟩ := h1 _ h5
  obtain ⟨a', b', c', d', e', g', i'⟩ := h2 _ h5
  unfold rootBoxAt
  dsimp only
  rw [psiZeroNarrow_of_width ⟨a, b, c, d, e, g, i.trans h3.le⟩,
    psiZeroNarrow_of_width ⟨a', b', c', d', e', g', i'.trans h4.le⟩]
  rfl

/-- The integer in a short interval, if there is one. -/
def intIn? (e : Encl) : Option AzInt :=
  let c := AzInt.mkNorm (!e.2.isNegative) ((floorScaled e.2 1 + 1) >>> 1)
  if le e.1 (ofAzInt c) && le (ofAzInt c) e.2 then some c else none

theorem intIn?_some {e : Encl} {l h : ℝ} (hl : e.1.toVal = some (l : EReal)) (hh : e.2.toVal = some (h : EReal))
    {c : AzInt} (hc : intIn? e = some c) : l ≤ c.toInt ∧ (c.toInt : ℝ) ≤ h := by
  unfold intIn? at hc
  dsimp only at hc
  split_ifs at hc with h1
  obtain rfl := Option.some.inj hc
  rw [Bool.and_eq_true, le_eq_true_iff hl (toVal_ofAzInt _), le_eq_true_iff (toVal_ofAzInt _) hh] at h1
  exact h1

theorem intIn?_of_mem {e : Encl} {l h : ℝ} (hl : e.1.toVal = some (l : EReal)) (hh : e.2.toVal = some (h : EReal))
    (hw : h - l ≤ 1 / 4) {g : ℤ} (h1 : l ≤ g) (h2 : (g : ℝ) ≤ h) : ∃ c, intIn? e = some c ∧ c.toInt = g := by
  have hs := toVal_sign_of_isNegative hh
  have key : (AzInt.mkNorm (!e.2.isNegative) ((floorScaled e.2 1 + 1) >>> 1)).toInt = g := by
    obtain ⟨f1, f2⟩ := floorScaled_spec hh 1
    rw [toInt_mkNorm, show ((floorScaled e.2 1 + 1) >>> 1).toNat = (floorScaled e.2 1 + 1).toNat / 2 ^ 1 from
      AzNat.toNat_shiftRight _ _, AzNat.toNat_add, AzNat.toNat_one]
    generalize (floorScaled e.2 1).toNat = F at f1 f2
    rw [pow_one] at f1 f2
    have hF : (F + 1) / 2 = g.natAbs := by
      have a1 : |h| ≤ |(g : ℝ)| + 1 / 4 := by
        have := abs_sub_abs_le_abs_sub h g
        rw [abs_of_nonneg (by linarith : 0 ≤ h - g)] at this; linarith
      have a2 : |(g : ℝ)| ≤ |h| + 1 / 4 := by
        have := abs_sub_abs_le_abs_sub (g : ℝ) h
        rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ h - g)] at this; linarith
      have a3 : |(g : ℝ)| = (g.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [a3] at a1 a2
      have b1 : (F : ℝ) < 2 * g.natAbs + 1 := by linarith
      have b2 : (2 * g.natAbs : ℝ) < F + 2 := by linarith
      have b1' : F < 2 * g.natAbs + 1 := by exact_mod_cast b1
      have b2' : 2 * g.natAbs < F + 2 := by exact_mod_cast b2
      omega
    rw [pow_one, hF]
    cases hn : e.2.isNegative
    · have : (-1 : ℝ) < g := by linarith [hs.2 hn]
      have : (-1 : ℤ) < g := by exact_mod_cast this
      simp only [Bool.not_false, ↓reduceIte]
      omega
    · have : (g : ℝ) < 1 := by linarith [hs.1 hn]
      have : g < 1 := by exact_mod_cast this
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega
  refine ⟨_, ?_, key⟩
  unfold intIn?
  dsimp only
  rw [ite_eq_left]
  rw [Bool.and_eq_true, le_eq_true_iff hl (toVal_ofAzInt _), le_eq_true_iff (toVal_ofAzInt _) hh, key]
  exact ⟨h1, h2⟩

/-! ### The root -/

/-- The working precision at the start of the search. -/
def rootStart (z : AzGaussianRat) (n : ℕ) : ℕ := 64 + n.size + z.den.size

/-- The principal `n`-th root of `z ≠ 0`, if it is in `ℚ(i)`. -/
def gaussRoot? (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (n : ℕ) (hn : n ≠ 0) : Option AzGaussianRat :=
  let b := searchCertified (rootBoxAt z n (n.size + 2)) (rootStart z n)
    (rootBoxAt_exists h0 hn _ _ (by unfold rootStart; omega))
  match intIn? b.1, intIn? b.2 with
  | some x, some y =>
    if AzGaussianInt.pow ⟨x, y⟩ n = AzGaussianRat.scaleNum z.num (z.den.pow (n - 1)) then
      some (AzGaussianRat.ofNumDen ⟨x, y⟩ z.den) else none
  | _, _ => none

/-- The rectangle encloses `D z^(1/n)`, and its sides are shorter than `1/(4n)`. -/
theorem rootBox_spec (h0 : z.toComplex ≠ 0) {n : ℕ} (hn : n ≠ 0) (sn : Bool) {b : Encl × Encl}
    (hb : b = searchCertified (rootBoxAt z n (n.size + 2)) (rootStart z n)
      (rootBoxAt_exists h0 hn _ _ (by unfold rootStart; omega))) :
    ∃ l h : ℝ, (if sn then b.2 else b.1).1.toVal = some (l : EReal) ∧ (if sn then b.2 else b.1).2.toVal = some (h : EReal) ∧
      l ≤ partOf sn (rootVal z n) ∧ partOf sn (rootVal z n) ≤ h ∧ h - l ≤ 1 / (4 * n) ∧ h - l ≤ 1 / 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨f, hf⟩ := searchCertified_eq (rootBoxAt z n (n.size + 2)) (rootStart z n)
    (rootBoxAt_exists h0 hn _ _ (by unfold rootStart; omega))
  rw [← hb] at hf
  have hw : 64 ≤ rootStart z n * 2 ^ f := by
    have : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    calc 64 ≤ rootStart z n * 1 := by unfold rootStart; omega
      _ ≤ _ := Nat.mul_le_mul_left _ this
  unfold rootBoxAt at hf
  dsimp only at hf
  split_ifs at hf with h1
  rw [Bool.and_eq_true] at h1
  obtain rfl := Option.some.inj hf
  have hsz : (1 / 2 : ℝ) ^ (n.size + 2) ≤ 1 / (4 * n) := by
    have h2 : (n : ℝ) < 2 ^ n.size := by exact_mod_cast Nat.lt_size_self n
    rw [pow_add, one_div, inv_pow, one_div, mul_inv, mul_comm]
    have := inv_anti₀ hn' h2.le
    norm_num
    linarith
  have hsz' : (1 / 2 : ℝ) ^ (n.size + 2) ≤ 1 / 4 := by
    rw [pow_add]
    have : (1 / 2 : ℝ) ^ n.size ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    norm_num; linarith
  have go : ∀ sn : Bool, psiZeroNarrow (rootEncl sn z n (rootStart z n * 2 ^ f)) (2 * (n.size + 2)) = true →
      ∃ l h : ℝ, (rootEncl sn z n (rootStart z n * 2 ^ f)).1.toVal = some (l : EReal) ∧
        (rootEncl sn z n (rootStart z n * 2 ^ f)).2.toVal = some (h : EReal) ∧
        l ≤ partOf sn (rootVal z n) ∧ partOf sn (rootVal z n) ≤ h ∧ h - l ≤ 1 / (4 * n) ∧ h - l ≤ 1 / 4 := fun sn hn' => by
    obtain ⟨ε, -, hε⟩ := rootEncl_eCv sn h0 hn
    obtain ⟨l, h, a, b, c, d, -⟩ := hε _ hw
    obtain ⟨l', h', a', b', c', d', e⟩ := psiZeroNarrow_spec (x := partOf sn (rootVal z n)) ⟨l, h, a, b, c, d⟩ hn'
    rw [Nat.mul_div_cancel_left _ two_pos] at e
    exact ⟨l', h', a', b', c', d', e.trans hsz, e.trans hsz'⟩
  cases sn
  · exact go false h1.1
  · exact go true h1.2

theorem rootVal_pow {n : ℕ} (hn : n ≠ 0) :
    rootVal z n ^ n = toComplex (ofAzGaussianInt (AzGaussianRat.scaleNum z.num (z.den.pow (n - 1)))) := by
  unfold rootVal
  rw [mul_pow, Complex.cpow_nat_inv_pow _ hn]
  have h := toComplex_num z
  rw [toComplex_ofAzGaussianInt] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [Complex.re_mul_ofReal] at h1
  rw [Complex.im_mul_ofReal] at h2
  dsimp only at h1 h2
  have e : ((z.den.toNat : ℝ) : ℂ) ^ n = (((z.den.toNat : ℝ) ^ (n - 1) * z.den.toNat : ℝ) : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]; push_cast; rfl
  rw [toComplex_ofAzGaussianInt, e]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simp only [AzGaussianRat.toInt_scaleNum_re, AzNat.toNat_pow]
    push_cast; rw [h1]; ring
  · rw [Complex.im_ofReal_mul]
    simp only [AzGaussianRat.toInt_scaleNum_im, AzNat.toNat_pow]
    push_cast; rw [h2]; ring

theorem ofAzGaussianInt_pow (g : AzGaussianInt) (n : ℕ) :
    toComplex (ofAzGaussianInt (AzGaussianInt.pow g n)) = toComplex (ofAzGaussianInt g) ^ n := by
  have e : ∀ g : AzGaussianInt, toComplex (ofAzGaussianInt g) = GaussianInt.toComplex g.toGaussianInt := fun g => by
    rw [toComplex_ofAzGaussianInt, GaussianInt.toComplex_def]
    apply Complex.ext <;> simp
  rw [e, e, AzGaussianInt.toGaussianInt_pow, map_pow]

theorem den_mul_ofNumDen (g : AzGaussianInt) : ((z.den.toNat : ℝ) : ℂ) * (AzGaussianRat.ofNumDen g z.den).toComplex
    = toComplex (ofAzGaussianInt g) := by
  have hD := (den_pos z).ne'
  rw [AzGaussianRat.toComplex_eq_hom, AzGaussianRat.toGaussianRat_ofNumDen _ _ z.den_nz, toComplex_ofAzGaussianInt]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    show (z.den.toNat : ℝ) * (((g.re.toInt : ℚ) / (z.den.toNat : ℚ) : ℚ) : ℝ) = g.re.toInt
    push_cast; field_simp
  · rw [Complex.im_ofReal_mul]
    show (z.den.toNat : ℝ) * (((g.im.toInt : ℚ) / (z.den.toNat : ℚ) : ℚ) : ℝ) = g.im.toInt
    push_cast; field_simp

/-- **The root** that `gaussRoot?` finds is the principal one. -/
theorem gaussRoot?_some (h0 : z.toComplex ≠ 0) {n : ℕ} (hn : n ≠ 0) {r : AzGaussianRat}
    (h : gaussRoot? z h0 n hn = some r) : r.toComplex = z.toComplex ^ ((n : ℕ) : ℂ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hD : ((z.den.toNat : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (den_pos z).ne'
  unfold gaussRoot? at h
  dsimp only at h
  obtain ⟨b, hb⟩ : ∃ b, b = searchCertified (rootBoxAt z n (n.size + 2)) (rootStart z n)
      (rootBoxAt_exists h0 hn _ _ (by unfold rootStart; omega)) := ⟨_, rfl⟩
  rw [← hb] at h
  split at h
  swap
  · simp at h
  next x y hx hy =>
  split_ifs at h with hg
  obtain rfl := Option.some.inj h
  refine mul_left_cancel₀ hD ?_
  rw [den_mul_ofNumDen]
  show _ = rootVal z n
  have hpow : toComplex (ofAzGaussianInt ⟨x, y⟩) ^ n = rootVal z n ^ n := by
    rw [← ofAzGaussianInt_pow, hg, rootVal_pow hn]
  obtain ⟨l, u, a1, a2, a3, a4, a5, -⟩ := rootBox_spec h0 hn false hb
  obtain ⟨l', u', b1, b2, b3, b4, b5, -⟩ := rootBox_spec h0 hn true hb
  obtain ⟨c1, c2⟩ := intIn?_some a1 a2 hx
  obtain ⟨d1, d2⟩ := intIn?_some b1 b2 hy
  refine eq_of_pow_eq_of_near hn hpow ?_ ?_
  · -- a Gaussian integer that is not `0`
    have hne : rootVal z n ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero hD
      ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hn))).mpr h0))
    have h1 : 1 ≤ ‖rootVal z n ^ n‖ := by
      rw [rootVal_pow hn, toComplex_ofAzGaussianInt] at hne ⊢
      generalize (AzGaussianRat.scaleNum z.num (z.den.pow (n - 1))).re.toInt = p at hne ⊢
      generalize (AzGaussianRat.scaleNum z.num (z.den.pow (n - 1))).im.toInt = q at hne ⊢
      have h2 : p ≠ 0 ∨ q ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hne (by rw [hc.1, hc.2]; apply Complex.ext <;> simp)
      rcases h2 with h2 | h2
      · exact (show (1 : ℝ) ≤ |(p : ℝ)| by exact_mod_cast Int.one_le_abs h2).trans (Complex.abs_re_le_norm ⟨p, q⟩)
      · exact (show (1 : ℝ) ≤ |(q : ℝ)| by exact_mod_cast Int.one_le_abs h2).trans (Complex.abs_im_le_norm ⟨p, q⟩)
    rw [norm_pow] at h1
    by_contra hc
    exact absurd h1 (not_le.mpr (pow_lt_one₀ (norm_nonneg _) (not_le.mp hc) hn))
  · rw [toComplex_ofAzGaussianInt]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    have e1 : |(x.toInt : ℝ) - (rootVal z n).re| ≤ 1 / (4 * n) := by
      have a3' : l ≤ (rootVal z n).re := a3
      have a4' : (rootVal z n).re ≤ u := a4
      rw [abs_le]; constructor <;> linarith
    have e2 : |(y.toInt : ℝ) - (rootVal z n).im| ≤ 1 / (4 * n) := by
      have b3' : l' ≤ (rootVal z n).im := b3
      have b4' : (rootVal z n).im ≤ u' := b4
      rw [abs_le]; constructor <;> linarith
    refine (add_le_add e1 e2).trans_lt ?_
    rw [← add_div, div_lt_div_iff₀ (by positivity) hn']
    nlinarith

/-- If `gaussRoot?` finds no root, the principal one is not in `ℚ(i)`. -/
theorem gaussRoot?_none (h0 : z.toComplex ≠ 0) {n : ℕ} (hn : n ≠ 0) (h : gaussRoot? z h0 n hn = none) :
    z.toComplex ^ ((n : ℕ) : ℂ)⁻¹ ∉ gaussField := by
  intro hK
  have hR : rootVal z n ∈ gaussField := by
    unfold rootVal
    refine gaussField.mul_mem ?_ hK
    have := ratCast_mem_gaussField (z.den.toNat : ℚ)
    exact_mod_cast this
  have hpow := rootVal_pow (z := z) hn
  rw [toComplex_ofAzGaussianInt] at hpow
  obtain ⟨p, q, hpq⟩ := exists_int_root hR hn hpow
  obtain ⟨b, hb⟩ : ∃ b, b = searchCertified (rootBoxAt z n (n.size + 2)) (rootStart z n)
      (rootBoxAt_exists h0 hn _ _ (by unfold rootStart; omega)) := ⟨_, rfl⟩
  obtain ⟨l, u, a1, a2, a3, a4, -, a5⟩ := rootBox_spec h0 hn false hb
  obtain ⟨l', u', b1, b2, b3, b4, -, b5⟩ := rootBox_spec h0 hn true hb
  have hre : partOf false (rootVal z n) = p := by rw [hpq]; rfl
  have him : partOf true (rootVal z n) = q := by rw [hpq]; rfl
  rw [hre] at a3 a4
  rw [him] at b3 b4
  obtain ⟨x, hx, hx'⟩ := intIn?_of_mem a1 a2 a5 a3 a4
  obtain ⟨y, hy, hy'⟩ := intIn?_of_mem b1 b2 b5 b3 b4
  simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
  have hg : AzGaussianInt.pow ⟨x, y⟩ n = AzGaussianRat.scaleNum z.num (z.den.pow (n - 1)) := by
    have h1 : toComplex (ofAzGaussianInt (AzGaussianInt.pow ⟨x, y⟩ n))
        = toComplex (ofAzGaussianInt (AzGaussianRat.scaleNum z.num (z.den.pow (n - 1)))) := by
      rw [ofAzGaussianInt_pow, ← rootVal_pow hn, toComplex_ofAzGaussianInt, hpq, hx', hy']
    rw [toComplex_ofAzGaussianInt, toComplex_ofAzGaussianInt] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    dsimp only at h2 h3
    refine AzGaussianInt.toGaussianInt_injective (Zsqrtd.ext ?_ ?_)
    · exact_mod_cast h2
    · exact_mod_cast h3
  unfold gaussRoot? at h
  dsimp only at h
  rw [← hb, hx, hy] at h
  simp only at h
  rw [ite_eq_left hg] at h
  exact absurd h (by simp)

end

end Azurite
