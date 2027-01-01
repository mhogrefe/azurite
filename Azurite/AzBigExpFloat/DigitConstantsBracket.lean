/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.SumDiv
public import Azurite.AzBigExpFloat.Equiv.Ziv
public import Azurite.AzNat.Equiv.Combinatorics.Primorial
public import Azurite.AzNat.Equiv.Pow
public import Azurite.Theory.DigitConstants

@[expose] public section

/-!
# The brackets of the constants of Liouville, Champernowne, and Copeland and Erdős

A truncation of the expansion of a constant `x` in base `b` gives `(N + l)/d < x ≤ (N + u)/d` for integers `N` and `d` and small numbers `l` and `u`
(`Theory/DigitConstants.lean`).  `fracApprox (N, d, l, u)` rounds both ends exactly (`sumDivPrecRound`), and `fracLoop` is Ziv's loop with such
fractions.  The constants are irrational, so no fuel is needed.

* **Champernowne, and Copeland and Erdős** (`concatFrac`): the first `k` words, joined by binary splitting (`concatSplit`), `l = 0` and `u = 1`.  The number
  `k` is chosen so that the words have about `W` bits (`champCount`, and `primeCut` for the primes); it is at least `log₂ W`, which is all that the
  proof of termination needs.
* **Champernowne in a large base** (`champernowneNear`): `b/(b − 1)² − 3 b^(1−b) < x ≤ b/(b − 1)² − b^(−b)`, if this is accurate enough.  Not only is
  this fast: for `b = 2^k + 1`, the fraction is a short binary number, and so close to `x` that no digits could tell on which side `x` is.
* **Liouville** (`liouvilleFrac`): the first `n!` digits, for the least `n` for which the first `(n + 1)!` digits have at least `W` bits.  The rest is
  only about `b^(−(n+1)!)`, so `N` and `d` are much shorter than `W` bits, and the bracket also decides if `x` is extremely close to `N/d` and
  this is a short number, as for `b = 2`.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-! ### The loop -/

/-- `N`, `d`, `l` and `u`. -/
abbrev FracBounds : Type := AzNat × AzNat × AzBigExpFloat × AzBigExpFloat

/-- The numbers `(N + l)/d` and `(N + u)/d`, for `t = (N, d, l, u)`. -/
def fracApprox (t : FracBounds) : Roundable × Roundable :=
  let n := ofAzNat t.1
  let d := ofAzNat t.2.1
  (fun p mode => sumDivPrecRound [n, t.2.2.1] d p mode, fun p mode => sumDivPrecRound [n, t.2.2.2] d p mode)

/-- `(N + l)/d < x ≤ (N + u)/d`, and `(u − l)/d ≤ ε`. -/
def FracEncl (t : FracBounds) (x ε : ℝ) : Prop :=
  0 < t.2.1.toNat ∧ ∃ l u : ℝ, t.2.2.1.toVal = some (l : EReal) ∧ t.2.2.2.toVal = some (u : EReal) ∧ ((t.1.toNat : ℝ) + l) / t.2.1.toNat < x ∧
    x ≤ ((t.1.toNat : ℝ) + u) / t.2.1.toNat ∧ (u - l) / t.2.1.toNat ≤ ε

theorem fracApprox_spec {t : FracBounds} {x ε : ℝ} (h : FracEncl t x ε) :
    ∃ lv hv : ℝ, Rounds (fracApprox t).1 lv ∧ Rounds (fracApprox t).2 hv ∧ lv ≤ x ∧ x ≤ hv ∧ hv - lv ≤ ε := by
  obtain ⟨hd, l, u, hl, hu, h1, h2, h3⟩ := h
  have hn := toVal_ofAzNat t.1
  have hdv := toVal_ofAzNat t.2.1
  have hd0 : (0 : ℝ) < t.2.1.toNat := by exact_mod_cast hd
  have key : ∀ {y : AzBigExpFloat} {s : ℝ}, y.toVal = some (s : EReal) →
      Rounds (fun p mode => sumDivPrecRound [ofAzNat t.1, y] (ofAzNat t.2.1) p mode) ((t.1.toNat + s) / t.2.1.toNat) := fun {y s} hy p _ mode => by
    have hs : Spec.sum [ofAzNat t.1, y] = some ((t.1.toNat + s : ℝ) : EReal) := by
      simp only [Spec.sum, List.foldr_cons, List.foldr_nil, hn, hy, Option.bind_some]
      rw [← EReal.coe_zero, Spec.add_coe_coe, Option.bind_some, Spec.add_coe_coe, add_zero]
    beta_reduce
    rw [sumDivPrecRound_eq _ (isFinite_of_toVal_coe hdv) (by rw [fval_of_toVal_coe hdv]; exact hd0), hs, fval_of_toVal_coe hdv,
      Option.bind_some, Spec.div_coe_coe _ _ hd0.ne']
  exact ⟨_, _, key hl, key hu, h1.le, h2, by rw [← sub_div, add_sub_add_left_eq_sub]; exact h3⟩

variable {t : ℕ → FracBounds} {x : ℝ}

/-- Fractions next to `x` whose distance tends to `0`. -/
def FracData (t : ℕ → FracBounds) (x : ℝ) : Prop :=
  0 < x ∧ Irrational x ∧ ∀ W, 1 ≤ W → FracEncl (t W) x (2 / W)

theorem fracLoop_exists (h : ∃ x, FracData t x) (p : ℕ) [NeZero p] (mode : RoundingMode) : ∃ f : ℕ,
    (roundingPossible (fracApprox (t ((p + zivGuardBits) * 2 ^ f))).1 (fracApprox (t ((p + zivGuardBits) * 2 ^ f))).2 p mode).isSome = true := by
  obtain ⟨x, h0, hirr, h⟩ := h
  refine exists_isSome_of_not_mem_threshold p mode (fun W => fracApprox (t W)) h0.ne' (not_mem_floatSet_of_irrational p hirr) (fun W : ℕ => 2 / (W : ℝ))
    (tendsto_const_div_atTop_nhds_zero_nat 2) 1 (fun W hW => fracApprox_spec (h W hW)) _ (by unfold zivGuardBits; omega)

/-- Ziv's loop for the fractions `t W`. -/
def fracLoop (t : ℕ → FracBounds) (h : ∃ x, FracData t x) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoopCertified (fun W => fracApprox (t W)) p mode (p + zivGuardBits) (fracLoop_exists h p mode)

theorem fracLoop_eq (h : FracData t x) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    fracLoop t ⟨x, h⟩ p mode = roundVal p mode (some (x : EReal)) :=
  zivLoopCertified_eq_threshold' p mode _ _ (not_mem_floatSet_of_irrational p h.2.1) _ (by unfold zivGuardBits; omega)
    (fun W hW => by
      obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ := fracApprox_spec (h.2.2 W (by unfold zivGuardBits at hW; omega))
      exact ⟨lv, hv, h1, h2, h3, h4⟩) _

/-! ### Concatenations -/

/-- The integer with the digits of the words `a lo, …, a (lo + n − 1)`, and `b` to the number of the digits. -/
def concatSplit (B : AzNat) (b : ℕ) (a : ℕ → ℕ) (lo n : ℕ) : AzNat × AzNat :=
  if n = 0 then (0, 1)
  else if n = 1 then (AzNat.ofNat (a lo), B.pow (digitLen b (a lo)))
  else
    let l := concatSplit B b a lo (n / 2)
    let r := concatSplit B b a (lo + n / 2) (n - n / 2)
    (l.1 * r.2 + r.1, l.2 * r.2)
termination_by n
decreasing_by all_goals omega

theorem concat_append (b : ℕ) (a : ℕ → ℕ) (m n : ℕ) :
    concatExp b a (m + n) = concatExp b a m + concatExp b (fun i => a (m + i)) n ∧
      concatNum b a (m + n) = concatNum b a m * b ^ concatExp b (fun i => a (m + i)) n + concatNum b (fun i => a (m + i)) n := by
  induction n with
  | zero => simp [concatExp, concatNum]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [← add_assoc]
    constructor
    · rw [concatExp, h1, concatExp]; ring
    · rw [concatNum, h2, concatNum, concatExp, pow_add]; ring

theorem concatSplit_spec {B : AzNat} {b : ℕ} (hB : B.toNat = b) (n : ℕ) : ∀ (a : ℕ → ℕ) (lo : ℕ),
    (concatSplit B b a lo n).1.toNat = concatNum b (fun i => a (lo + i)) n ∧
      (concatSplit B b a lo n).2.toNat = b ^ concatExp b (fun i => a (lo + i)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a lo
    rw [concatSplit]
    split_ifs with h0 h1
    · subst h0; exact ⟨AzNat.toNat_zero, by simp [concatExp]⟩
    · subst h1
      simp only [concatNum, concatExp, AzNat.toNat_ofNat, AzNat.toNat_pow, hB, zero_mul, zero_add, add_zero]
      exact ⟨trivial, trivial⟩
    · obtain ⟨l1, l2⟩ := ih (n / 2) (by omega) a lo
      obtain ⟨r1, r2⟩ := ih (n - n / 2) (by omega) a (lo + n / 2)
      obtain ⟨e1, e2⟩ := concat_append b (fun i => a (lo + i)) (n / 2) (n - n / 2)
      rw [Nat.add_sub_cancel' (Nat.div_le_self n 2)] at e1 e2
      simp only [← add_assoc] at e1 e2
      dsimp only
      rw [AzNat.toNat_add, AzNat.toNat_mul, AzNat.toNat_mul, l1, l2, r1, r2, e1, e2, pow_add]
      exact ⟨rfl, rfl⟩

/-- The fraction with the first `k` words. -/
def concatFrac (b : UInt64) (a : ℕ → ℕ) (k : ℕ) : FracBounds :=
  let s := concatSplit b.toAzNat b.toNat a 0 k
  (s.1, s.2, zero, one)

/-- `log₂ W` words are enough for an error `2/W`. -/
theorem concatFrac_encl {b : UInt64} (hb : 2 ≤ b.toNat) {a a' : ℕ → ℕ} (ha : ∀ i, 0 < a i) {k W : ℕ} (hk : Nat.log2 W ≤ k)
    (haa : ∀ i < k, a' i = a i) (hW : 1 ≤ W) : FracEncl (concatFrac b a' k) (concatReal b.toNat a) (2 / W) := by
  obtain ⟨h1, h2⟩ := concatSplit_spec (UInt64.toNat_toAzNat b) k a' 0
  simp only [zero_add] at h1 h2
  have e : ∀ n ≤ k, concatExp b.toNat a' n = concatExp b.toNat a n ∧ concatNum b.toNat a' n = concatNum b.toNat a n := fun n hn => by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih (by omega)
      rw [concatExp, concatExp, concatNum, concatNum, i1, i2, haa n (by omega)]
      exact ⟨rfl, rfl⟩
  obtain ⟨e1, e2⟩ := e k le_rfl
  obtain ⟨b1, b2⟩ := concatReal_bounds hb ha k
  have hpos : 0 < b.toNat ^ concatExp b.toNat a k := Nat.pow_pos (by omega)
  have hle : W ≤ 2 * b.toNat ^ concatExp b.toNat a k := by
    have h3 : W < 2 ^ (Nat.log2 W + 1) := Nat.lt_log2_self
    have h4 : 2 ^ Nat.log2 W ≤ b.toNat ^ concatExp b.toNat a k :=
      (Nat.pow_le_pow_right two_pos (hk.trans (le_concatExp _ _ _))).trans (Nat.pow_le_pow_left hb _)
    rw [pow_succ] at h3
    omega
  unfold concatFrac FracEncl
  dsimp only
  rw [h1, h2, e1, e2]
  refine ⟨hpos, 0, 1, by rw [toVal_zero, EReal.coe_zero], toVal_one', ?_, ?_, ?_⟩
  · push_cast; rw [add_zero]; exact b1
  · push_cast; exact b2
  · have h5 : (0 : ℝ) < W := by exact_mod_cast hW
    have h6 : (0 : ℝ) < ((b.toNat ^ concatExp b.toNat a k : ℕ) : ℝ) := by exact_mod_cast hpos
    rw [sub_zero, div_le_div_iff₀ h6 h5, one_mul]
    exact_mod_cast hle

/-- A number of digits in base `b` that has at least `W` bits. -/
def digitsForBits (b W : ℕ) : ℕ := 16 * W / Nat.log2 (b ^ 16) + 1

/-- The number of the integers `1, 2, …` with `D` digits altogether: `pw = b^(k−1)`, and the numbers with `k` or more digits have to give `D` more. -/
def champCount.go (b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, pw, _ => pw
  | fuel + 1, k, pw, D =>
    let c := (b - 1) * pw * k
    if D ≤ c then pw - 1 + (D + k - 1) / k else champCount.go b fuel (k + 1) (pw * b) (D - c)

/-- The number of the integers `1, 2, …` with about `D` digits altogether. -/
def champCount (b D : ℕ) : ℕ := champCount.go b (Nat.log2 D + 1) 1 1 D

/-- `b/(b − 1)²` with an upper and a lower bound of the difference to Champernowne's constant, for `g = ⌊log₂ b⌋`. -/
def champernowneNear (b : UInt64) (g : ℕ) : FracBounds :=
  (b.toAzNat, (AzNat.ofNat (b.toNat - 1)).pow 2, -powerOf2 (AzInt.ofInt (2 - ((b.toNat - 3) * g : ℕ))),
    -powerOf2 (AzInt.ofInt (-(b.toNat * (g + 1) : ℕ))))

/-- The fraction for Champernowne's constant with about `W` bits. -/
def champernowneFrac (b : UInt64) (W : ℕ) : FracBounds :=
  let g := Nat.log2 b.toNat
  if W + 2 ≤ (b.toNat - 3) * g then champernowneNear b g
  else concatFrac b (fun i => i + 1) (max (champCount b.toNat (digitsForBits b.toNat W)) (Nat.log2 W))

theorem toVal_neg_real {y : AzBigExpFloat} {v : ℝ} (h : y.toVal = some (v : EReal)) : (-y).toVal = some ((-v : ℝ) : EReal) := by
  rw [toVal_neg, h, Option.map_some, EReal.coe_neg]

theorem champernowneNear_encl {b : UInt64} (hb : 3 ≤ b.toNat) {W : ℕ} (hW : 1 ≤ W) (h : W + 2 ≤ (b.toNat - 3) * Nat.log2 b.toNat) :
    FracEncl (champernowneNear b (Nat.log2 b.toNat)) (champernowneReal b.toNat) (2 / W) := by
  set B := b.toNat
  set g := Nat.log2 B
  obtain ⟨h1, h2⟩ := champernowneReal_near (b := B) (by omega)
  have hBR : (3 : ℝ) ≤ B := by exact_mod_cast hb
  have hgb : (2 : ℝ) ^ g ≤ B := by exact_mod_cast Nat.log2_self_le (show B ≠ 0 by omega)
  have hgb' : (B : ℝ) ≤ 2 ^ (g + 1) := by exact_mod_cast (Nat.lt_log2_self (n := B)).le
  have hc1 : (1 : ℝ) ≤ ((B : ℝ) - 1) ^ 2 := one_le_pow₀ (by linarith)
  have hc : (0 : ℝ) < ((B : ℝ) - 1) ^ 2 := by linarith
  have hl := toVal_neg_real (toVal_powerOf2 (AzInt.ofInt (2 - ((B - 3) * g : ℕ))))
  have hu := toVal_neg_real (toVal_powerOf2 (AzInt.ofInt (-(B * (g + 1) : ℕ))))
  rw [AzInt.toInt_ofInt, zpow_sub₀ two_ne_zero, zpow_natCast] at hl
  rw [AzInt.toInt_ofInt, zpow_neg, zpow_natCast] at hu
  have hd : (((B - 1) ^ 2 : ℕ) : ℝ) = ((B : ℝ) - 1) ^ 2 := by push_cast [Nat.cast_sub (show 1 ≤ B by omega)]; ring
  unfold champernowneNear FracEncl
  dsimp only
  rw [UInt64.toNat_toAzNat, AzNat.toNat_pow, AzNat.toNat_ofNat, hd]
  refine ⟨Nat.pow_pos (by omega), _, _, hl, hu, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ h1
    rw [← sub_eq_add_neg, sub_div]
    refine sub_le_sub_left ?_ _
    rw [div_le_div_iff₀ (by positivity) hc]
    have e : (B : ℝ) ^ (B - 1) = (B : ℝ) ^ (B - 3) * (B : ℝ) ^ 2 := by rw [← pow_add]; congr 1; omega
    have h3 : (2 : ℝ) ^ ((B - 3) * g) ≤ (B : ℝ) ^ (B - 3) := by rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hgb _
    have h4 : (1 : ℝ) ≤ (B : ℝ) ^ (B - 3) / 2 ^ ((B - 3) * g) := (one_le_div (by positivity)).mpr h3
    have h5 : ((B : ℝ) - 1) ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 3 * ((B : ℝ) - 1) ^ 2 ≤ 4 * (B : ℝ) ^ 2 * 1 := by nlinarith
      _ ≤ 4 * (B : ℝ) ^ 2 * ((B : ℝ) ^ (B - 3) / 2 ^ ((B - 3) * g)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [e]; norm_num; ring
  · refine h2.trans ?_
    rw [← sub_eq_add_neg, sub_div]
    refine sub_le_sub_left ?_ _
    have h3 : (B : ℝ) ^ B ≤ 2 ^ (B * (g + 1)) := by rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hgb' _
    calc ((2 : ℝ) ^ (B * (g + 1)))⁻¹ / ((B : ℝ) - 1) ^ 2 ≤ (2 ^ (B * (g + 1)))⁻¹ := div_le_self (by positivity) hc1
      _ ≤ 1 / (B : ℝ) ^ B := by rw [one_div]; exact inv_anti₀ (by positivity) h3
  · have h3 : (0 : ℝ) < ((2 : ℝ) ^ (B * (g + 1)))⁻¹ := by positivity
    have h4 : (2 : ℝ) ^ (W + 2) ≤ 2 ^ ((B - 3) * g) := pow_le_pow_right₀ (by norm_num) h
    have h5 : (W : ℝ) ≤ 2 ^ W := by exact_mod_cast Nat.lt_two_pow_self.le
    have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
    have h6 : (2 : ℝ) ^ (2 : ℤ) / 2 ^ ((B - 3) * g) ≤ 2 / W := by
      rw [div_le_div_iff₀ (by positivity) hW0]
      rw [pow_add] at h4
      norm_num at h4 ⊢
      linarith
    refine (div_le_self ?_ hc1).trans ?_
    · have h7 : ((2 : ℝ) ^ (B * (g + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have h8 : (2 : ℝ) ^ ((B - 3) * g) ≤ 2 ^ (B * (g + 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ _))
      have h9 : ((2 : ℝ) ^ (B * (g + 1)))⁻¹ ≤ 2 ^ (2 : ℤ) / 2 ^ ((B - 3) * g) := by
        rw [inv_eq_one_div]
        exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) h8
      linarith
    · linarith

theorem champernowneFrac_data {b : UInt64} (hb : 2 ≤ b.toNat) : FracData (champernowneFrac b) (champernowneReal b.toNat) := by
  have hb0 : (0 : ℝ) ≤ (concatNum b.toNat (fun i => i + 1) 0 : ℝ) / (b.toNat : ℝ) ^ concatExp b.toNat (fun i => i + 1) 0 := by positivity
  refine ⟨hb0.trans_lt (concatReal_bounds hb (fun _ => Nat.succ_pos _) 0).1, irrational_champernowneReal hb, fun W hW => ?_⟩
  unfold champernowneFrac
  dsimp only
  split_ifs with h
  · refine champernowneNear_encl ?_ hW h
    by_contra hc
    rw [show b.toNat - 3 = 0 by omega, zero_mul] at h
    omega
  · exact concatFrac_encl hb (fun _ => Nat.succ_pos _) (le_max_right _ _) (fun _ _ => rfl) hW

/-- The number of the first numbers of a list with `D` digits altogether. -/
def primeCut (b : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], i => i
  | D, q :: l, i => if D = 0 then i else primeCut b (D - digitLen b q) l (i + 1)

/-- A number of primes that have `D` digits altogether. -/
def primeEnough (b D : ℕ) : ℕ := 3 * D / (2 * digitLen b D) + 16

/-- The fraction for the Copeland–Erdős constant with about `W` bits. -/
def copelandErdosFrac (b : UInt64) (W : ℕ) : FracBounds :=
  let D := digitsForBits b.toNat W
  let K := primeEnough b.toNat D + Nat.log2 W
  let q := AzNat.firstPrimes K
  concatFrac b (fun i => q.getD i 0) (min K (max (primeCut b.toNat D q.toList 0) (Nat.log2 W)))

theorem copelandErdosFrac_data {b : UInt64} (hb : 2 ≤ b.toNat) : FracData (copelandErdosFrac b) (copelandErdosReal b.toNat) := by
  have hp : ∀ i, 0 < Nat.nth Nat.Prime i := fun i => (Nat.prime_nth_prime i).pos
  have hb0 : (0 : ℝ) ≤ (concatNum b.toNat (Nat.nth Nat.Prime) 0 : ℝ) / (b.toNat : ℝ) ^ concatExp b.toNat (Nat.nth Nat.Prime) 0 := by positivity
  refine ⟨hb0.trans_lt (concatReal_bounds hb hp 0).1, irrational_copelandErdosReal hb,
    fun W hW => concatFrac_encl hb hp (le_min (Nat.le_add_left _ _) (le_max_right _ _)) (fun i hi => ?_) hW⟩
  obtain ⟨h1, h2⟩ := AzNat.firstPrimes_spec (primeEnough b.toNat (digitsForBits b.toNat W) + Nat.log2 W)
  have hi' : i < (AzNat.firstPrimes (primeEnough b.toNat (digitsForBits b.toNat W) + Nat.log2 W)).size := by
    rw [h1]; exact lt_of_lt_of_le hi (min_le_left _ _)
  rw [← h2 i hi']
  simp [Array.getD, hi']

/-! ### Liouville's constant -/

open Nat (factorial)

theorem exists_factorial (g W : ℕ) (hg : 0 < g) : ∃ n : ℕ, W ≤ (n + 1).factorial * g :=
  ⟨W, ((Nat.le_succ W).trans (Nat.self_le_factorial _)).trans (Nat.le_mul_of_pos_right _ hg)⟩

/-- The integer with the first `n!` digits. -/
def liouvilleNumAz (B : AzNat) : ℕ → AzNat
  | 0 => 0
  | n + 1 => liouvilleNumAz B n * B.pow ((n + 1).factorial - n.factorial) + 1

theorem toNat_liouvilleNumAz {B : AzNat} {b : ℕ} (hB : B.toNat = b) (n : ℕ) : (liouvilleNumAz B n).toNat = liouvilleNum b n := by
  induction n with
  | zero => exact AzNat.toNat_zero
  | succ n ih => rw [liouvilleNumAz, liouvilleNum, AzNat.toNat_add, AzNat.toNat_mul, AzNat.toNat_pow, ih, hB, AzNat.toNat_one]

/-- The fraction for Liouville's constant with an error of about `W` bits, for `g = ⌊log₂ b⌋`. -/
def liouvilleFrac (b : UInt64) (W : ℕ) : FracBounds :=
  let g := Nat.log2 b.toNat
  if hg : 0 < g then
    let n := Nat.find (exists_factorial g W hg)
    (liouvilleNumAz b.toAzNat n, b.toAzNat.pow n.factorial, zero, powerOf2 (AzInt.ofInt (1 - (n * n.factorial * g : ℕ))))
  else (0, 1, zero, one)

theorem liouvilleFrac_data {b : UInt64} (hb : 2 ≤ b.toNat) : FracData (liouvilleFrac b) (liouvilleReal b.toNat) := by
  have hg : 0 < Nat.log2 b.toNat := (Nat.le_log2 (by omega)).mpr (by omega)
  have hb0 : (0 : ℝ) ≤ (liouvilleNum b.toNat 0 : ℝ) / (b.toNat : ℝ) ^ (Nat.factorial 0) := by positivity
  refine ⟨hb0.trans_lt (liouvilleReal_bounds hb 0).1, irrational_liouvilleReal hb, fun W hW => ?_⟩
  unfold liouvilleFrac
  dsimp only
  rw [dite_eq_left hg]
  have hn := Nat.find_spec (exists_factorial (Nat.log2 b.toNat) W hg)
  set g := Nat.log2 b.toNat
  set n := Nat.find (exists_factorial g W hg)
  have hB := UInt64.toNat_toAzNat b
  have hbR : (0 : ℝ) < b.toNat := by exact_mod_cast (show 0 < b.toNat by omega)
  have hgb : (2 : ℝ) ^ g ≤ b.toNat := by exact_mod_cast Nat.log2_self_le (show b.toNat ≠ 0 by omega)
  have hfac : (n + 1).factorial = n * n.factorial + n.factorial := by rw [Nat.factorial_succ]; ring
  obtain ⟨b1, b2⟩ := liouvilleReal_bounds hb n
  have hD : (0 : ℝ) < (b.toNat : ℝ) ^ n.factorial := by positivity
  have hu := toVal_powerOf2 (AzInt.ofInt (1 - (n * n.factorial * g : ℕ)))
  rw [AzInt.toInt_ofInt, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast] at hu
  unfold FracEncl
  dsimp only
  rw [toNat_liouvilleNumAz hB, AzNat.toNat_pow, hB]
  have hP : ∀ m : ℕ, (2 : ℝ) ^ (m * g) ≤ (b.toNat : ℝ) ^ m := fun m => by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hgb _
  refine ⟨Nat.pow_pos (by omega), 0, _, by rw [toVal_zero, EReal.coe_zero], hu, ?_, ?_, ?_⟩
  · push_cast; rw [add_zero]; exact b1
  · push_cast
    refine b2.trans ?_
    rw [add_div]
    refine add_le_add le_rfl ?_
    rw [hfac, pow_add, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left two_pos.le (by positivity) (hP _)) hD.le
  · push_cast
    have h1 : (W : ℝ) ≤ (2 : ℝ) ^ (n * n.factorial * g) * (b.toNat : ℝ) ^ n.factorial := by
      calc (W : ℝ) ≤ (2 : ℝ) ^ W := by exact_mod_cast Nat.lt_two_pow_self.le
        _ ≤ (2 : ℝ) ^ (n * n.factorial * g + n.factorial * g) := pow_le_pow_right₀ (by norm_num) (by rw [← add_mul, ← hfac]; exact hn)
        _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_left (hP _) (by positivity)
    rw [sub_zero, div_div]
    exact div_le_div_of_nonneg_left two_pos.le (by exact_mod_cast hW) h1

end Azurite.AzBigExpFloat
