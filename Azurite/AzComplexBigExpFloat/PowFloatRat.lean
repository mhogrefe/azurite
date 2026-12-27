/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
module

public import Azurite.AzComplexBigExpFloat.PowFloatRatSeries
public import Azurite.AzComplexBigExpFloat.Equiv.PowRule
public import Azurite.Theory.Transcendental.GaussianGap

@[expose] public section

/-!
# A part of `z ^ w` for floats `z` and a Gaussian rational `w`

`floatPowRatPart sn a b w` is the real part (the imaginary part for `sn`) of `(a + bi) ^ w` for finite floats with
`a + bi ≠ 0` and a Gaussian rational `w`, correctly rounded (`floatPowRatPart_eq`).

* If both parts of `w` are dyadic, `w` is a complex float (`dyadicFloat`), and the power is `powFinitePart`.
* A real `w = m/n`.  Let `N ≥ 3` be the odd part of `n`.  If one part of `z` is smaller than the other by more than
  `gapBound` binary places, `z` is not an `N`-th power in `ℚ(i)` (`not_pow_of_gap`), so both parts of the power are irrational
  (`irrational_of_unbalanced`), and the certified loop ends.  Otherwise `z = 2^(qn) z''` for a Gaussian rational `z''` of a
  moderate size, and the part is that of `z'' ^ w` (`powRatPart`, which finds the rational parts) times `2^(qm)`.
* Another `w`.  The floats of absolute value `1` are `±1` and `±i`; they are Gaussian rationals (`powRatPart`).  For another
  `z` both parts are irrational (this uses Schanuel's conjecture), and the certified loop ends.

The loops use the enclosure `floatRatEncl`, and when it does not decide, the bracket next to an axis of
`PowFloatRatAxis.lean` (`altApprox`), for a base with one part extremely small compared with the other.  For a real `w` the
base is scaled first, so that the point on the axis is a Gaussian rational of a moderate size; otherwise the bracket is only
used next to `±1` and `±i`.
-/

namespace Azurite

open AzBigExpFloat Filter Topology
open AzComplexBigExpFloat hiding one isZero

variable {a b : AzBigExpFloat}

/-! ### Dyadic exponents -/

/-- Is the denominator a power of two? -/
def isDyadic (q : AzRat) : Bool := decide (q.den = (1 : AzNat) <<< (q.den.size - 1))

/-- The float of a rational number whose denominator is a power of two. -/
def dyadicFloat (q : AzRat) : AzBigExpFloat := ofAzInt q.numInt <<< AzInt.ofInt (-((q.den.size - 1 : ℕ) : ℤ))

theorem dyadicFloat_spec {q : AzRat} (h : isDyadic q = true) :
    (dyadicFloat q).toVal = some ((((q.toRat : ℚ) : ℝ) : ℝ) : EReal) := by
  have hd : q.den.toNat = 2 ^ (q.den.size - 1) := by
    have := congrArg AzNat.toNat (of_decide_eq_true h)
    rwa [AzNat.toNat_hShiftLeft, AzNat.toNat_one, Nat.shiftLeft_eq, one_mul] at this
  have hs := toVal_shiftLeft_of_toVal (toVal_ofAzInt q.numInt) (AzInt.ofInt (-((q.den.size - 1 : ℕ) : ℤ)))
  rw [AzInt.toInt_ofInt] at hs
  unfold dyadicFloat
  rw [hs]
  congr 2
  rw [AzRat.toRat_eq_numInt_div]
  push_cast
  rw [hd, zpow_neg, zpow_natCast]
  push_cast
  rfl

/-- The odd part of the denominator. -/
def oddDen (q : AzRat) : ℕ := (q.den >>> q.den.trailingZeros.getD 0).toNat

theorem oddDen_spec (q : AzRat) : Odd (oddDen q) ∧ oddDen q ∣ q.den.toNat := by
  have hn : q.den.toNat ≠ 0 := (AzRat.den_toNat_pos q).ne'
  have he : q.den.trailingZeros.getD 0 = multiplicity 2 q.den.toNat := by
    rw [AzNat.trailingZeros_eq_padicValNat _ q.den_nz]; rfl
  have hfin : FiniteMultiplicity 2 q.den.toNat := Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.pos_of_ne_zero hn⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 q.den.toNat
  have hmodd : m % 2 = 1 := by
    by_contra hc
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) ⟨t, by rw [pow_succ, mul_assoc, ← ht]; exact hm⟩
  have hshift : oddDen q = m := by
    unfold oddDen
    rw [he, AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_eq_mul_right (by positivity) hm
  rw [hshift]
  exact ⟨Nat.odd_iff.mpr hmodd, ⟨_, by rw [mul_comm]; exact hm⟩⟩

/-! ### Bases with one part much smaller than the other -/

/-- If the binary places of the two parts differ by more than this, `a + bi` is not an `N`-th power. -/
def gapBound (N : ℕ) (a b : AzBigExpFloat) : ℕ := N * (N.size + (oddForm a).2.1.size + (oddForm b).2.1.size)

/-- Is one part smaller than the other by more than `gapBound` binary places? -/
def isUnbalanced (N : ℕ) (a b : AzBigExpFloat) : Bool :=
  a.isNormal && b.isNormal && decide (3 ≤ N) &&
    decide (AzInt.compare (AzInt.ofInt (gapBound N a b)) ((oddForm a).2.2 - (oddForm b).2.2).abs.toAzInt = .lt)

/-- `±1`. -/
def sgnInt (s : Bool) : ℤ := if s then 1 else -1

theorem sgnInt_sq (s : Bool) : sgnInt s ^ 2 = 1 := by cases s <;> rfl

theorem sgnInt_cast (s : Bool) : ((sgnInt s : ℤ) : ℝ) = if s then 1 else -1 := by cases s <;> simp [sgnInt]

theorem sgnInt_odd (s : Bool) : Odd (sgnInt s) := by cases s <;> decide

theorem gap_ineq {N G os ob so : ℕ} (hN : N ≠ 0) (hos : os < 2 ^ so) (hbig : 1 ≤ ob) (hG : N * (N.size + so) < G) :
    (((N : ℤ) ^ 2 + 1) * (os : ℤ) ^ 2) ^ N < ((ob : ℤ) * 2 ^ G) ^ 2 := by
  have four : ∀ s : ℕ, (2 ^ s) ^ 2 = 4 ^ s := fun s => by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : N ^ 2 + 1 ≤ 4 ^ N.size := by
    have := Nat.lt_size_self N
    have h2 : (N + 1) ^ 2 ≤ (2 ^ N.size) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [four] at h2
    have e : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by ring
    omega
  have h2 : os ^ 2 < 4 ^ so := by
    have := Nat.pow_lt_pow_left hos two_ne_zero
    rwa [four] at this
  have h3 : (N ^ 2 + 1) * os ^ 2 < 4 ^ (N.size + so) := by
    rw [pow_add]
    calc (N ^ 2 + 1) * os ^ 2 ≤ 4 ^ N.size * os ^ 2 := Nat.mul_le_mul_right _ h1
      _ < 4 ^ N.size * 4 ^ so := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
  have h4 : ((N ^ 2 + 1) * os ^ 2) ^ N < (ob * 2 ^ G) ^ 2 := by
    calc ((N ^ 2 + 1) * os ^ 2) ^ N < (4 ^ (N.size + so)) ^ N := Nat.pow_lt_pow_left h3 hN
      _ = 4 ^ (N * (N.size + so)) := by rw [← pow_mul, mul_comm]
      _ ≤ 4 ^ G := Nat.pow_le_pow_right (by norm_num) hG.le
      _ = (1 * 2 ^ G) ^ 2 := by rw [one_mul, four]
      _ ≤ (ob * 2 ^ G) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hbig) 2
  exact_mod_cast h4

/-- The same for numbers in the form `±o 2^E` with odd `o`. -/
theorem irrational_of_forms (sn : Bool) {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N) {x y : ℝ} {sa sb : Bool}
    {oa ob za zb : ℕ} {Ea Eb : ℤ} (ea : x = sgnInt sa * oa * 2 ^ Ea) (eb : y = sgnInt sb * ob * 2 ^ Eb)
    (oa1 : oa % 2 = 1) (ob1 : ob % 2 = 1) (hoa : oa < 2 ^ za) (hob : ob < 2 ^ zb)
    (hcmp : ((N * (N.size + za + zb) : ℕ) : ℤ) < |Ea - Eb|) {m : ℤ} {n : ℕ} (hn : n ≠ 0) (hNn : N ∣ n)
    (hc : IsCoprime m (n : ℤ)) : Irrational (partOf sn ((⟨x, y⟩ : ℂ) ^ ((m / n : ℝ) : ℂ))) := by
  have hoa1 : 1 ≤ oa := by omega
  have hob1 : 1 ≤ ob := by omega
  have hN0 : N ≠ 0 := by omega
  have hodd' : ∀ (s : ℤ) (o : ℕ), Odd s → o % 2 = 1 → Odd (s * (o : ℤ)) := fun s o hs ho =>
    hs.mul (by exact_mod_cast Nat.odd_iff.mpr ho)
  have hsq : ∀ (s : Bool) (o G : ℕ), (sgnInt s * (o : ℤ) * 2 ^ G) ^ 2 = ((o : ℤ) * 2 ^ G) ^ 2 := fun s o G => by
    rw [mul_assoc, mul_pow, sgnInt_sq, one_mul]
  have hsq' : ∀ (s : Bool) (o : ℕ), (sgnInt s * (o : ℤ)) ^ 2 = (o : ℤ) ^ 2 := fun s o => by
    rw [mul_pow, sgnInt_sq, one_mul]
  have hev : ∀ (s : ℤ) (o G : ℕ), 1 ≤ G → Even (s * (o : ℤ) * 2 ^ G) := fun s o G hG =>
    Even.mul_left (Int.even_pow.mpr ⟨even_two, by omega⟩) _
  have hle1 : N * (N.size + zb) ≤ N * (N.size + za + zb) := Nat.mul_le_mul_left N (by omega)
  have hle2 : N * (N.size + za) ≤ N * (N.size + za + zb) := Nat.mul_le_mul_left N (by omega)
  rcases lt_or_ge Eb Ea with hlt | hge
  · obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Ea - Eb := ⟨(Ea - Eb).toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [abs_of_pos (by omega)] at hcmp
    have hG' : N * (N.size + zb) < G := by omega
    have hgap := gap_ineq (ob := oa) hN0 hob hoa1 hG'
    rw [← hsq sa oa G, ← hsq' sb ob] at hgap
    have hG1 : 1 ≤ G := by omega
    refine irrational_cpow_of_gap sn hodd hN (hev (sgnInt sa) oa G hG1) (hodd' (sgnInt sb) ob (sgnInt_odd _) ob1) hgap Eb
      (Or.inl ?_) hn hNn hc
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, ea]
      push_cast
      rw [show Ea = Eb + G by omega, zpow_add₀ two_ne_zero, zpow_natCast]
      ring
    · rw [Complex.im_ofReal_mul, eb]
      push_cast
      ring
  · obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Eb - Ea := ⟨(Eb - Ea).toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [abs_of_nonpos (by omega)] at hcmp
    have hG' : N * (N.size + za) < G := by omega
    have hgap := gap_ineq (ob := ob) hN0 hoa hob1 hG'
    rw [← hsq sb ob G, ← hsq' sa oa] at hgap
    have hG1 : 1 ≤ G := by omega
    refine irrational_cpow_of_gap sn hodd hN (hev (sgnInt sb) ob G hG1) (hodd' (sgnInt sa) oa (sgnInt_odd _) oa1) hgap Ea
      (Or.inr ?_) hn hNn hc
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, ea]
      push_cast
      ring
    · rw [Complex.im_ofReal_mul, eb]
      push_cast
      rw [show Eb = Ea + G by omega, zpow_add₀ two_ne_zero, zpow_natCast]
      ring

/-- **Both parts of `z ^ (m/n)` are irrational** if one part of `z` is much smaller than the other. -/
theorem irrational_of_unbalanced (sn : Bool) {N : ℕ} (hodd : Odd N) (hu : isUnbalanced N a b = true) {m : ℤ} {n : ℕ}
    (hn : n ≠ 0) (hNn : N ∣ n) (hc : IsCoprime m (n : ℤ)) :
    Irrational (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ ((m / n : ℝ) : ℂ))) := by
  simp only [isUnbalanced, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨⟨hna, hnb⟩, hN⟩, hcmp⟩ := hu
  obtain ⟨oa1, ea⟩ := oddForm_spec hna
  obtain ⟨ob1, eb⟩ := oddForm_spec hnb
  have hAz : ∀ n : AzNat, n.toAzInt.toInt = n.toNat := fun _ => rfl
  rw [AzInt.compare_eq_compare_toInt, compare_lt_iff_lt, AzInt.toInt_ofInt, hAz, ← AzInt.toNat_abs, Int.natCast_natAbs,
    AzInt.toInt_sub] at hcmp
  rw [← sgnInt_cast] at ea eb
  have hsz : ∀ o : AzNat, o.toNat < 2 ^ o.size := fun o => by
    have := Nat.lt_size_self o.toNat
    rwa [AzNat.size_toNat] at this
  exact irrational_of_forms sn hodd hN ea eb oa1 ob1 (hsz _) (hsz _) hcmp hn hNn hc

/-! ### Powers of two in the base -/

theorem fval_shiftLeft {x : AzBigExpFloat} (hx : x.isFinite = true) (k : AzInt) :
    (x <<< k).isFinite = true ∧ fval (x <<< k) = fval x * 2 ^ k.toInt := by
  have h := toVal_shiftLeft_of_toVal (toVal_of_isFinite hx) k
  exact ⟨isFinite_of_toVal_coe h, fval_of_toVal_coe h⟩

/-- `(z 2^(−kn)) ^ (m/n) 2^(km) = z ^ (m/n)`. -/
theorem cpow_scale (sn : Bool) {z : ℂ} (hz : z ≠ 0) (k m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    partOf sn (z ^ ((m / n : ℝ) : ℂ))
      = partOf sn ((z * (((2 : ℝ) ^ (-(k * n)) : ℝ) : ℂ)) ^ ((m / n : ℝ) : ℂ)) * 2 ^ (k * m) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : (0 : ℝ) < (2 : ℝ) ^ (k * n) := zpow_pos two_pos _
  set z' := z * (((2 : ℝ) ^ (-(k * n)) : ℝ) : ℂ) with hz'
  have hz'0 : z' ≠ 0 := mul_ne_zero hz (Complex.ofReal_ne_zero.mpr (zpow_pos (two_pos : (0 : ℝ) < 2) _).ne')
  have hzz : z = (((2 : ℝ) ^ (k * n) : ℝ) : ℂ) * z' := by
    rw [hz', mul_comm, mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero,
      Complex.ofReal_one, mul_one]
  have key : z ^ ((m / n : ℝ) : ℂ) = (((2 : ℝ) ^ (k * m) : ℝ) : ℂ) * z' ^ ((m / n : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz'0]
    conv_lhs => rw [hzz, Complex.log_ofReal_mul hc hz'0, add_mul, Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.log_zpow]
    congr 1
    rw [show ((k * n : ℤ) : ℝ) * Real.log 2 * (m / n) = ((k * m : ℤ) : ℝ) * Real.log 2 by
      push_cast; field_simp, mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_intCast]
  rw [key]
  unfold partOf
  cases sn
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.re_ofReal_mul]; ring
  · simp only [↓reduceIte, Complex.im_ofReal_mul]; ring

theorem gaussOf_ne_zero (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    (gaussOf a b).toComplex ≠ 0 := by
  rw [toComplex_gaussOf ha hb]
  intro hz
  rcases h0 with h | h
  · exact h (congrArg Complex.re hz)
  · exact h (congrArg Complex.im hz)

/-! ### The loop -/

/-- The enclosures of a part of `(a + bi) ^ w`. -/
def floatRatEncl (sn : Bool) (a b : AzBigExpFloat) (w : AzGaussianRat) : ℕ → Encl :=
  cpowEncl sn a b (ofAzInt w.num.re) (ofAzInt w.num.im) (ofAzNat w.den)

theorem floatRatEncl_eCv (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0)
    (w : AzGaussianRat) : ECv (floatRatEncl sn a b w) (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex)) := by
  have hu := toVal_ofAzInt w.num.re
  have hv := toVal_ofAzInt w.num.im
  have hd := toVal_ofAzNat w.den
  have h := cpowEncl_eCv sn ha hb h0 (isFinite_of_toVal_coe hu) (isFinite_of_toVal_coe hv) (isFinite_of_toVal_coe hd)
    (by rw [fval_of_toVal_coe hd]; exact den_pos w)
  rw [fval_of_toVal_coe hu, fval_of_toVal_coe hv, fval_of_toVal_coe hd] at h
  have e : w.toComplex = ⟨(w.num.re.toInt : ℝ) / w.den.toNat, (w.num.im.toInt : ℝ) / w.den.toNat⟩ := by
    apply Complex.ext
    · exact toComplex_re_eq w
    · exact toComplex_im_eq w
  rw [e]
  exact h

/-- The bracket at the working precision `w`: the enclosure, and then `alt`. -/
def altApprox (A : ℕ → Encl) (alt : ℕ → Option (Roundable × Roundable)) (p : ℕ) (mode : RoundingMode) (w : ℕ) :
    Roundable × Roundable :=
  let r := listApprox [] A w
  if (roundingPossible r.1 r.2 p mode).isSome then r else firstDeciding p mode r [fun _ => alt w]

theorem altApprox_spec {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) {alt : ℕ → Option (Roundable × Roundable)} (p : ℕ)
    (mode : RoundingMode) {w : ℕ} (hw : 64 ≤ w) (halt : ∀ q, alt w = some q → IsBracket q x) :
    IsBracket (altApprox A alt p mode w) x := by
  have near : IsBracket (listApprox [] A w) x := by
    obtain ⟨ε, -, hA'⟩ := hA
    obtain ⟨lv, hv', h1, h2, h3, h4, -⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) (hA' w hw) hw
    rw [realSum_nil, zero_add] at h3 h4
    exact ⟨lv, hv', h1, h2, h3, h4⟩
  unfold altApprox
  dsimp only
  split_ifs
  · exact near
  refine firstDeciding_spec near fun f hf q hq => ?_
  rw [List.mem_singleton] at hf
  subst hf
  exact halt q hq

theorem altApprox_isSome_exists {A : ℕ → Encl} {x : ℝ} (hA : ECv A x) (alt : ℕ → Option (Roundable × Roundable))
    (p : ℕ) [NeZero p] (mode : RoundingMode) (hirr : Irrational x) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (altApprox A alt p mode (w₀ * 2 ^ f)).1 (altApprox A alt p mode (w₀ * 2 ^ f)).2 p
      mode).isSome = true := by
  obtain ⟨ε, hε, hA'⟩ := hA
  have hη : Tendsto (fun w => ε w + (5 * (2 * (|x| + ε w) + 1)) * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by
    have := hε.add (((((hε.const_add |x|).const_mul 2).add_const 1).const_mul 5).mul tendsto_half_pow)
    simpa using this
  obtain ⟨f, hf⟩ := exists_isSome_of_irrational_threshold p mode _ hirr _ hη 64 (fun W hW => by
    obtain ⟨lv, hv', h1, h2, h3, h4, h5⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) (hA' W hW) hW
    rw [realSum_nil, zero_add] at h3 h4
    exact ⟨lv, hv', h1, h2, h3.le, h4, h5⟩) w₀ hw₀
  refine ⟨f, ?_⟩
  unfold altApprox
  dsimp only
  rw [ite_eq_left hf]
  exact hf

/-- The working precision at the start: large exponents need more bits. -/
def floatRatStart (a b : AzBigExpFloat) (w : AzGaussianRat) (p : ℕ) : ℕ :=
  p + zivGuardBits + (expOf a).abs.size + (expOf b).abs.size + (w.num.re.abs.size - w.den.size)
    + (w.num.im.abs.size - w.den.size)

theorem floatRatStart_ge (a b : AzBigExpFloat) (w : AzGaussianRat) (p : ℕ) : 64 ≤ floatRatStart a b w p := by
  unfold floatRatStart zivGuardBits; omega

/-- The certified loop for an irrational part. -/
def floatRatLoop (sn : Bool) (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (w : AzGaussianRat) (alt : ℕ → Option (Roundable × Roundable))
    (hirr : Irrational (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex))) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoopCertified (altApprox (floatRatEncl sn a b w) alt p mode) p mode (floatRatStart a b w p)
    (altApprox_isSome_exists (floatRatEncl_eCv sn ha hb h0 w) alt p mode hirr _
      (lt_of_lt_of_le (by norm_num) (floatRatStart_ge a b w p)))

theorem floatRatLoop_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0)
    (w : AzGaussianRat) {alt : ℕ → Option (Roundable × Roundable)}
    (halt : ∀ W, 64 ≤ W → ∀ q, alt W = some q → IsBracket q (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex)))
    (hirr : Irrational (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex))) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    floatRatLoop sn a b ha hb h0 w alt hirr p mode
      = roundVal p mode (some ((partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex) : ℝ) : EReal)) := by
  unfold floatRatLoop
  exact zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p hirr) _
    (lt_of_lt_of_le (by norm_num) (floatRatStart_ge a b w p))
    (fun W hW => by
      obtain ⟨lv, hv', h1, h2, h3, h4⟩ := altApprox_spec (floatRatEncl_eCv sn ha hb h0 w) p mode (w := W)
        (le_trans (floatRatStart_ge a b w p) hW) (halt W (le_trans (floatRatStart_ge a b w p) hW))
      exact ⟨lv, hv', h1, h2, h3.le, h4⟩) _

/-! ### The exponent as a quotient -/

theorem toComplex_of_im_zero {w : AzGaussianRat} (hv : w.im = 0) :
    w.toComplex = (((w.re.numInt.toInt : ℝ) / w.re.den.toNat : ℝ) : ℂ) := by
  have hu : ((w.re.toRat : ℚ) : ℝ) = (w.re.numInt.toInt : ℝ) / w.re.den.toNat := by
    rw [AzRat.toRat_eq_numInt_div]; push_cast; rfl
  have hw : w.toComplex = ⟨(w.re.numInt.toInt : ℝ) / w.re.den.toNat, ((w.im.toRat : ℚ) : ℝ)⟩ := by rw [← hu]; rfl
  rw [hw, hv, AzRat.toRat_zero]
  apply Complex.ext <;> simp

theorem coprime_re (w : AzGaussianRat) : IsCoprime w.re.numInt.toInt (w.re.den.toNat : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact w.re.toRat.reduced

/-- The parts of a float base that is not on the unit circle are irrational, for an exponent that is not real. -/
theorem irrational_of_nonreal (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0)
    (hU : ¬ isUnitFloat a b = true) {w : AzGaussianRat} (hv : w.im ≠ 0) :
    Irrational (partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex)) := by
  have hn : fval a * fval a + fval b * fval b ≠ 1 := fun h => by
    refine hU ?_
    have hone : ∀ {x : AzBigExpFloat}, x.isFinite = true → (fval x = 1 ∨ fval x = -1) → eqIEEE x.abs one = true :=
      fun {x} hx h1 => (eqIEEE_iff _ _).mpr ⟨_, by
        rw [toVal_abs_of_isFinite hx]
        rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num, toVal_one'⟩
    have hzero : ∀ {x : AzBigExpFloat}, x.isFinite = true → fval x = 0 → x.isZero = true := fun {x} hx h1 => by
      by_contra hc
      have : x.isNormal = true := by
        cases x <;> simp_all [AzBigExpFloat.isFinite, AzBigExpFloat.isNormal, AzBigExpFloat.isZero]
      exact fval_normal_ne_zero this h1
    unfold isUnitFloat
    rcases dyadic_unit ha hb h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [hone ha h2, hzero hb h3]; rfl
    · rw [hzero ha h2, hone hb h3]; simp
  have hz0 : (⟨fval a, fval b⟩ : ℂ) ≠ 0 := fun hz => by
    rcases h0 with h | h
    · exact h (congrArg Complex.re hz)
    · exact h (congrArg Complex.im hz)
  obtain ⟨qa, ea⟩ := exists_rat_fval ha
  obtain ⟨qb, eb⟩ := exists_rat_fval hb
  have hw : w.toComplex = ⟨((w.re.toRat : ℚ) : ℝ), ((w.im.toRat : ℚ) : ℝ)⟩ := rfl
  rw [ea, eb] at hz0 hn
  rw [ea, eb, hw]
  exact irrational_cpow_part sn hz0 (by exact_mod_cast hn)
    (fun h => hv (AzRat.toRat_injective (by rw [h, AzRat.toRat_zero])))

/-! ### The part -/

theorem shift_parts_ne_zero (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (k : AzInt) :
    fval (a <<< k) ≠ 0 ∨ fval (b <<< k) ≠ 0 := by
  rw [(fval_shiftLeft ha k).2, (fval_shiftLeft hb k).2]
  exact h0.imp (fun h => mul_ne_zero h (zpow_pos two_pos _).ne') (fun h => mul_ne_zero h (zpow_pos two_pos _).ne')

/-- A part for a real `w`, for a base whose larger part has a moderate exponent. -/
def floatRatReal (sn : Bool) (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (w : AzGaussianRat) (hv : w.im = 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if hg : isUnbalanced (oddDen w.re) a b = true then
    floatRatLoop sn a b ha hb h0 w (axisRatBest sn p mode a b w) (by
      rw [toComplex_of_im_zero hv]
      exact irrational_of_unbalanced sn (oddDen_spec w.re).1 hg (AzRat.den_toNat_pos w.re).ne' (oddDen_spec w.re).2
        (coprime_re w)) p mode
  else powRatPart sn (gaussOf a b) w (gaussOf_ne_zero ha hb h0) p mode

theorem floatRatReal_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0)
    (w : AzGaussianRat) (hv : w.im = 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    floatRatReal sn a b ha hb h0 w hv p mode
      = roundVal p mode (some ((partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex) : ℝ) : EReal)) := by
  unfold floatRatReal
  by_cases hg : isUnbalanced (oddDen w.re) a b = true
  · rw [dite_eq_left hg]
    exact floatRatLoop_eq sn ha hb h0 w (axisRatBest_spec sn p mode ha hb w) _ p mode
  · rw [dite_eq_right hg, powRatPart_eq, toComplex_gaussOf ha hb]

/-- A part for a real `w = m/n`: that of `z 2^(−qn)`, times `2^(qm)`. -/
def floatRatScaled (sn : Bool) (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (w : AzGaussianRat) (hv : w.im = 0) (q : AzInt) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  ((floatRatReal sn (a <<< (-(q * w.re.den.toAzInt))) (b <<< (-(q * w.re.den.toAzInt))) (fval_shiftLeft ha _).1
      (fval_shiftLeft hb _).1 (shift_parts_ne_zero ha hb h0 _) w hv p mode).1 <<< (q * w.re.numInt),
    (floatRatReal sn (a <<< (-(q * w.re.den.toAzInt))) (b <<< (-(q * w.re.den.toAzInt))) (fval_shiftLeft ha _).1
      (fval_shiftLeft hb _).1 (shift_parts_ne_zero ha hb h0 _) w hv p mode).2)

theorem floatRatScaled_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0)
    (w : AzGaussianRat) (hv : w.im = 0) (q : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    floatRatScaled sn a b ha hb h0 w hv q p mode
      = roundVal p mode (some ((partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex) : ℝ) : EReal)) := by
  have hz0 : (⟨fval a, fval b⟩ : ℂ) ≠ 0 := fun hz => by
    rcases h0 with h | h
    · exact h (congrArg Complex.re hz)
    · exact h (congrArg Complex.im hz)
  have hk : (-(q * w.re.den.toAzInt)).toInt = -(q.toInt * (w.re.den.toNat : ℤ)) := by
    rw [AzInt.toInt_neg, AzInt.toInt_mul]; rfl
  unfold floatRatScaled
  rw [floatRatReal_eq, (fval_shiftLeft ha _).2, (fval_shiftLeft hb _).2]
  have hn : w.re.den.toNat ≠ 0 := (AzRat.den_toNat_pos w.re).ne'
  have hs := cpow_scale sn hz0 q.toInt w.re.numInt.toInt hn
  have e : (⟨fval a * 2 ^ (-(q * w.re.den.toAzInt)).toInt, fval b * 2 ^ (-(q * w.re.den.toAzInt)).toInt⟩ : ℂ)
      = (⟨fval a, fval b⟩ : ℂ) * (((2 : ℝ) ^ (-(q.toInt * (w.re.den.toNat : ℤ))) : ℝ) : ℂ) := by
    rw [hk]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [toComplex_of_im_zero hv, e, hs]
  have hr := roundVal_mul_two_zpow p mode (partOf sn (((⟨fval a, fval b⟩ : ℂ)
    * (((2 : ℝ) ^ (-(q.toInt * (w.re.den.toNat : ℤ))) : ℝ) : ℂ)) ^ (((w.re.numInt.toInt : ℝ) / w.re.den.toNat : ℝ) : ℂ)))
    (q * w.re.numInt)
  rw [AzInt.toInt_mul] at hr
  rw [hr]

/-- The exponent of the part with the larger exponent. -/
def largerExp (a b : AzBigExpFloat) : AzInt :=
  if a.isNormal && (!b.isNormal || decide (AzInt.compare (expOf b) (expOf a) ≠ .gt)) then expOf a else expOf b

/-- The bracket next to `±1` and `±i`. -/
def unitBracket (sn : Bool) (p : ℕ) (mode : RoundingMode) (a b : AzBigExpFloat) (w : AzGaussianRat) (W : ℕ) : Option (Roundable × Roundable) :=
  if eqIEEE (axisRot a b).2.1 one then axisRatBest sn p mode a b w W else none

/-- A part of `(a + bi) ^ w` for finite floats with `a + bi ≠ 0` and a Gaussian rational `w`, rounded to precision `p`
with `mode`, and the comparison with the exact value. -/
def floatPowRatPart (sn : Bool) (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (h0 : fval a ≠ 0 ∨ fval b ≠ 0) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if isDyadic w.re && isDyadic w.im then
    powFinitePart sn ⟨a, b⟩ ⟨dyadicFloat w.re, dyadicFloat w.im⟩ p mode
  else if hv : w.im = 0 then
    floatRatScaled sn a b ha hb h0 w hv (largerExp a b / w.re.den.toAzInt) p mode
  else if hU : isUnitFloat a b = true then powRatPart sn (gaussOf a b) w (gaussOf_ne_zero ha hb h0) p mode
  else floatRatLoop sn a b ha hb h0 w (unitBracket sn p mode a b w) (irrational_of_nonreal sn ha hb h0 hU hv) p mode

/-- **A part of `(a + bi) ^ w` is correctly rounded** for finite floats and a Gaussian rational `w`. -/
theorem floatPowRatPart_eq (sn : Bool) (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0)
    (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : floatPowRatPart sn a b ha hb h0 w p mode
      = roundVal p mode (some ((partOf sn ((⟨fval a, fval b⟩ : ℂ) ^ w.toComplex) : ℝ) : EReal)) := by
  have hz0 : (⟨fval a, fval b⟩ : ℂ) ≠ 0 := fun hz => by
    rcases h0 with h | h
    · exact h (congrArg Complex.re hz)
    · exact h (congrArg Complex.im hz)
  unfold floatPowRatPart
  by_cases hd : (isDyadic w.re && isDyadic w.im) = true
  · rw [ite_eq_left hd]
    rw [Bool.and_eq_true] at hd
    have h1 := dyadicFloat_spec hd.1
    have h2 := dyadicFloat_spec hd.2
    rw [powFinitePart_eq sn (z := ⟨a, b⟩) (w := ⟨dyadicFloat w.re, dyadicFloat w.im⟩) ((isFinite_iff _).mpr ⟨ha, hb⟩)
      (show toComplex ⟨a, b⟩ ≠ 0 from hz0)
      ((isFinite_iff _).mpr ⟨isFinite_of_toVal_coe h1, isFinite_of_toVal_coe h2⟩)]
    congr 5
    apply Complex.ext
    · exact fval_of_toVal_coe h1
    · exact fval_of_toVal_coe h2
  rw [ite_eq_right hd]
  by_cases hv : w.im = 0
  · rw [dite_eq_left hv]
    exact floatRatScaled_eq sn ha hb h0 w hv _ p mode
  · rw [dite_eq_right hv]
    by_cases hU : isUnitFloat a b = true
    · rw [dite_eq_left hU, powRatPart_eq, toComplex_gaussOf ha hb]
    · rw [dite_eq_right hU]
      refine floatRatLoop_eq sn ha hb h0 w (fun W hW q hq => ?_) _ p mode
      unfold unitBracket at hq
      split_ifs at hq
      exact axisRatBest_spec sn p mode ha hb w W hW q hq

end Azurite
