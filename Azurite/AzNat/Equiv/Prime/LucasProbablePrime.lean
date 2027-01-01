/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Prime.LucasProbablePrime
public import Azurite.AzNat.Equiv.Prime.MillerRabin
public import Azurite.AzNat.Equiv.JacobiSym
public import Azurite.AzNat.Equiv.IsSquare
public import Azurite.AzNat.Equiv.TestBit
public import Azurite.AzZMod.Instances
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-!
# Correctness of the Lucas probable prime test

* `mPow_eq`: binary powering is `z ^ e`.
* `lucasU Q`: the Lucas sequence `U_k(1, Q)`; `omega_pow_im`: `U_k` is the `ω`-coordinate of `ω^k`
  in `QuadraticAlgebra R (−Q) 1`, for every commutative ring `R`.
* `isLucasProbablePrime_iff`: for odd `n ≥ 3`, not a square, with Selfridge's `Q`, the test passes
  iff `n ∣ U_{n+1}(1, Q)`; `selfridgeQ_spec`: `Q = (1 − D)/4` with `(D/n) = −1`.
* `dvd_lucasU_of_prime`: `p ∣ U_{p+1}` when `(D/p) = −1` — Frobenius applied to
  `(2ω − 1)² = D` gives `ω^p = 1 − ω`, so `ω^{p+1} = Q`.
* **`isLucasProbablePrime_of_prime`**: every prime passes;
  `isStrongProbablePrime_of_prime`: every prime is a strong probable prime to every base.
-/

namespace Azurite.AzNat

open Polynomial in
/-! ### Binary powering -/

theorem mPowLoop_spec {M : Type*} [CommMonoid M] (z : M) (e : AzNat) :
    ∀ (i : Nat) (acc : M), mPowLoop z e i acc = acc ^ (2 ^ i) * z ^ (e.toNat % 2 ^ i)
  | 0, acc => by simp [mPowLoop, Nat.mod_one]
  | i + 1, acc => by
    rw [mPowLoop, mPowLoop_spec z e i, Nat.mod_pow_succ, testBit_eq_toNat_testBit,
      Nat.testBit_eq_decide_div_mod_eq]
    have h2 : (e.toNat / 2 ^ i) % 2 = 0 ∨ (e.toNat / 2 ^ i) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases h2 with h | h
    · rw [h]
      simp only [show decide ((0 : ℕ) = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        mul_zero, add_zero, pow_succ, pow_mul, mul_pow, pow_zero, one_mul]
    · rw [h]
      simp only [decide_true, ↓reduceIte, pow_succ, pow_mul, mul_one, pow_add, mul_pow, pow_zero,
        one_mul]
      ac_rfl

/-- **Binary powering is `z ^ e`.** -/
theorem mPow_eq {M : Type*} [CommMonoid M] (z : M) (e : AzNat) : mPow z e = z ^ e.toNat := by
  rw [mPow, mPowLoop_spec, one_pow, one_mul, Nat.mod_eq_of_lt]
  rw [← size_toNat]
  exact Nat.lt_size_self _

/-! ### The Lucas sequence -/

/-- The Lucas sequence `U_k(1, Q)`: `U₀ = 0`, `U₁ = 1`, `U_{k+2} = U_{k+1} − Q U_k`. -/
def lucasU (Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => lucasU Q (k + 1) - Q * lucasU Q k

theorem omega_pow_succ (R : Type*) [CommRing R] (Q : ℤ) : ∀ k : ℕ,
    ((⟨0, 1⟩ : QuadraticAlgebra R (-(Q : R)) 1) ^ (k + 1)).re = -(Q : R) * (lucasU Q k : R) ∧
    ((⟨0, 1⟩ : QuadraticAlgebra R (-(Q : R)) 1) ^ (k + 1)).im = (lucasU Q (k + 1) : R)
  | 0 => by simp [lucasU]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := omega_pow_succ R Q k
    rw [pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, h1, h2]
    simp only [lucasU]
    push_cast
    constructor <;> ring

/-- **`U_k` is the `ω`-coordinate of `ω^k`.** -/
theorem omega_pow_im {R : Type*} [CommRing R] (Q : ℤ) (k : ℕ) :
    ((⟨0, 1⟩ : QuadraticAlgebra R (-(Q : R)) 1) ^ k).im = (lucasU Q k : R) := by
  rcases k with _ | k
  · simp [lucasU]; rfl
  · exact (omega_pow_succ R Q k).2

/-! ### `d mod n` -/

theorem toNat_intModAz {n : AzNat} (hn : 0 < n.toNat) (d : ℤ) :
    ((intModAz n d).toNat : ℤ) = d % n.toNat := by
  have hnz : (n.toNat : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  set r0 := ofNat d.natAbs % n with hr0
  have hr0n : r0.toNat = d.natAbs % n.toNat := by rw [hr0, toNat_mod, toNat_ofNat]
  have hlt : r0.toNat < n.toNat := by rw [hr0n]; exact Nat.mod_lt _ hn
  unfold intModAz
  simp only
  rw [← hr0]
  -- `t` is in `[0, n)` and congruent to `d`
  have key : ∀ t : ℤ, 0 ≤ t → t < n.toNat → t ≡ d [ZMOD n.toNat] → t = d % n.toNat := by
    intro t h0 h1 hm
    have := hm.eq
    rw [Int.emod_eq_of_lt h0 h1] at this
    exact this
  have hmod : (r0.toNat : ℤ) ≡ (d.natAbs : ℤ) [ZMOD n.toNat] := by
    rw [hr0n]; push_cast; exact Int.mod_modEq _ _
  by_cases hneg : d < 0 ∧ r0.limbs.size ≠ 0
  · rw [ite_eq_left hneg, toNat_sub]
    have hr0pos : 0 < r0.toNat := by
      rw [Nat.pos_iff_ne_zero, Ne, toNat_eq_zero_iff]; exact hneg.2
    rw [Nat.cast_sub hlt.le]
    refine key _ (by omega) (by omega) ?_
    have hd : (d.natAbs : ℤ) = -d := by rw [Int.ofNat_natAbs_of_nonpos hneg.1.le]
    rw [hd] at hmod
    have : ((n.toNat : ℤ) - r0.toNat) ≡ 0 - (-d) [ZMOD n.toNat] :=
      Int.ModEq.sub (Int.emod_self.symm ▸ Int.mod_modEq _ _ |>.symm.trans (by simp [Int.ModEq])) hmod
    simpa using this
  · rw [ite_eq_right hneg]
    refine key _ (by omega) (by omega) ?_
    by_cases hd : d < 0
    · have hz : r0.limbs.size = 0 := by by_contra h; exact hneg ⟨hd, h⟩
      have h0 : r0.toNat = 0 := (toNat_eq_zero_iff r0).mpr hz
      rw [h0] at hmod ⊢
      have hd' : (d.natAbs : ℤ) = -d := by rw [Int.ofNat_natAbs_of_nonpos hd.le]
      rw [hd'] at hmod
      have := hmod.neg
      simpa using this
    · push Not at hd
      rwa [Int.natAbs_of_nonneg hd] at hmod

/-! ### Primes divide `U_{p+1}` -/

/-- **Every odd prime `p` with `(D/p) = −1` divides `U_{p+1}(1, Q)`**, `D = 1 − 4Q`. In
`R = (ℤ/p)[ω]`, `ω² = ω − Q`, the element `s = 2ω − 1` has `s² = D`, so by Euler's criterion
`s^p = −s`; Frobenius gives `s^p = 2ω^p − 1`, hence `ω^p = 1 − ω` and `ω^{p+1} = ω − ω² = Q`. -/
theorem dvd_lucasU_of_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (Q : ℤ)
    (hD : legendreSym p (1 - 4 * Q) = -1) : (p : ℤ) ∣ lucasU Q (p + 1) := by
  set R := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1 with hR
  have : CharP R p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  set ω : R := ⟨0, 1⟩ with hω
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
    · exact hp.out.one_lt.ne' h1
    · exact hp2 h1
  -- `s = 2ω − 1`, `s² = D`
  set two : R := ⟨2, 0⟩ with htwo
  set s : R := ⟨-1, 2⟩ with hs
  have hs_eq : s = two * ω - 1 := by
    rw [htwo, hω, QuadraticAlgebra.mk_mul_mk]
    ext
    · show -1 = 2 * 0 + -(Q : ZMod p) * 0 * 1 - 1; ring
    · show 2 = 2 * 1 + 0 * 0 + 1 * 0 * 1 - 0; ring
  set D : ZMod p := ((1 - 4 * Q : ℤ) : ZMod p) with hDdef
  have hs2 : s ^ 2 = ⟨D, 0⟩ := by
    rw [sq, hs, QuadraticAlgebra.mk_mul_mk]
    ext <;> simp [hDdef] <;> ring
  -- Euler's criterion
  have heuler : D ^ (p / 2) = -1 := by
    have := legendreSym.eq_pow p (1 - 4 * Q)
    rw [hD] at this
    rw [hDdef, ← this]; simp
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hp.out).mp hd with h1 | h1
      · omega
      · exact hp2 h1.symm
    · exact ⟨p / 2, by omega⟩
  have hm2 : p / 2 = m := by omega
  have hCpow : ∀ (x : ZMod p) (k : ℕ), (⟨x, 0⟩ : R) ^ k = ⟨x ^ k, 0⟩ := by
    intro x k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    | succ k ih => rw [pow_succ, ih, QuadraticAlgebra.mk_mul_mk]; ext <;> simp [pow_succ]
  have hsp : s ^ p = -s := by
    have e : s ^ p = s ^ (2 * m + 1) := congrArg (fun k : ℕ => s ^ k) hm
    rw [e, pow_succ, pow_mul, hs2, hCpow, ← hm2, heuler, hs, QuadraticAlgebra.mk_mul_mk]
    ext
    · show (-1) * (-1) + -(Q : ZMod p) * 0 * 2 = -(-1); ring
    · show (-1) * 2 + 0 * (-1) + 1 * 0 * 2 = -2; ring
  -- Frobenius
  have h2p : two ^ p = two := by
    rw [htwo, hCpow, ZMod.pow_card]
  have hfrob : s ^ p = two * ω ^ p - 1 := by
    rw [hs_eq, sub_pow_char, one_pow, mul_pow, h2p]
  have hX : two * (ω ^ p + ω - 1) = 0 := by
    have := hsp.symm.trans hfrob
    rw [hs_eq] at this
    have htwo2 : two = 2 := by rw [htwo]; ext <;> rfl
    linear_combination -this - htwo2
  have hinv : (⟨(2 : ZMod p)⁻¹, 0⟩ : R) * two = 1 := by
    rw [htwo, QuadraticAlgebra.mk_mul_mk]
    ext <;> simp [inv_mul_cancel₀ h2ne, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hωp : ω ^ p = 1 - ω := by
    have := congrArg (fun x => (⟨(2 : ZMod p)⁻¹, 0⟩ : R) * x) hX
    simp only [mul_zero, ← mul_assoc, hinv, one_mul] at this
    linear_combination this
  have hωp1 : ω ^ (p + 1) = ⟨(Q : ZMod p), 0⟩ := by
    rw [pow_succ, hωp, sub_mul, one_mul, hω, QuadraticAlgebra.mk_mul_mk]
    ext
    · show (0 : ZMod p) - (0 * 0 + -(Q : ZMod p) * 1 * 1) = Q; ring
    · show (1 : ZMod p) - (0 * 1 + 1 * 0 + 1 * 1 * 1) = 0; ring
  have him := omega_pow_im (R := ZMod p) Q (p + 1)
  rw [hωp1] at him
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him.symm

/-! ### Selfridge's search -/

theorem jacobi_intModAz {n : AzNat} (hn : n.toNat % 2 = 1) (d : ℤ) :
    jacobi (intModAz n d) n = jacobiSym d n.toNat := by
  rw [jacobi_eq _ _ hn, toNat_intModAz (by omega), ← jacobiSym.mod_left]

theorem intModAz_eq_zero_iff {n : AzNat} (hn : 0 < n.toNat) (d : ℤ) :
    (intModAz n d).limbs.size = 0 ↔ (n.toNat : ℤ) ∣ d := by
  rw [← toNat_eq_zero_iff, Int.dvd_iff_emod_eq_zero, ← toNat_intModAz hn]
  omega

theorem selfridgeD_mod_four (k : ℕ) : selfridgeD k % 4 = 1 := by
  unfold selfridgeD
  split_ifs with h <;> omega

/-- `Q = (1 − D)/4` exactly: `D = 1 − 4Q`. -/
theorem one_sub_four_mul (k : ℕ) : 1 - 4 * ((1 - selfridgeD k) / 4) = selfridgeD k := by
  have := selfridgeD_mod_four k
  omega

/-- What `selfridgeQ` returns: `Q = (1 − D_j)/4` for some `j` with `(D_j/n) = −1`. -/
theorem selfridgeQ_go_spec {n : AzNat} (hn : n.toNat % 2 = 1) {Q : ℤ} :
    ∀ (fuel k : ℕ), selfridgeQ.go n fuel k = some Q →
      ∃ j, k ≤ j ∧ Q = (1 - selfridgeD j) / 4 ∧ jacobiSym (selfridgeD j) n.toNat = -1
  | 0, _, h => by simp [selfridgeQ.go] at h
  | fuel + 1, k, h => by
    unfold selfridgeQ.go at h
    simp only at h
    rw [jacobi_intModAz hn] at h
    split_ifs at h with h1 h2
    · exact ⟨k, le_rfl, (Option.some.inj h).symm, h1⟩
    · obtain ⟨j, hj, hQ, hJ⟩ := selfridgeQ_go_spec hn fuel (k + 1) h
      exact ⟨j, by omega, hQ, hJ⟩

theorem selfridgeQ_spec {n : AzNat} (hn : n.toNat % 2 = 1) {Q : ℤ} (h : selfridgeQ n = some Q) :
    ∃ j, Q = (1 - selfridgeD j) / 4 ∧ jacobiSym (selfridgeD j) n.toNat = -1 := by
  obtain ⟨j, -, hQ, hJ⟩ := selfridgeQ_go_spec hn _ 0 h
  exact ⟨j, hQ, hJ⟩

/-- For an odd prime the search succeeds as soon as a `D_j`, `j < k + fuel`, is a non-residue. -/
theorem selfridgeQ_go_isSome {p : AzNat} [hp : Fact (Nat.Prime p.toNat)] (hp2 : p.toNat ≠ 2) :
    ∀ (fuel k : ℕ), (∃ j, k ≤ j ∧ j < k + fuel ∧ jacobiSym (selfridgeD j) p.toNat = -1) →
      (selfridgeQ.go p fuel k).isSome
  | 0, k, ⟨j, h1, h2, _⟩ => by omega
  | fuel + 1, k, ⟨j, h1, h2, hj⟩ => by
    have hodd : p.toNat % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p.toNat with h | h
      · exfalso
        rcases (Nat.dvd_prime hp.out).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1
        · omega
        · exact hp2 h1.symm
      · exact h
    unfold selfridgeQ.go
    simp only
    rw [jacobi_intModAz hodd]
    split_ifs with h3 h4
    · rfl
    · -- `(D/p) = 0` forces `p ∣ D`
      exfalso
      apply h4.2
      rw [intModAz_eq_zero_iff hp.out.pos]
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff] at h4
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4.1
    · refine selfridgeQ_go_isSome hp2 fuel (k + 1) ⟨j, ?_, by omega, hj⟩
      rcases lt_or_eq_of_le h1 with h | h
      · omega
      · subst h; exact absurd hj h3

/-- An odd prime has a non-residue among `D_0, …, D_{2p−1}`. -/
theorem exists_selfridgeD_nonresidue {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ j, j < 2 * p ∧ jacobiSym (selfridgeD j) p = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by exact_mod_cast h)
    have h2 : p ∣ 2 := hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using this)
    have := Nat.le_of_dvd (by norm_num) h2
    have := hp.out.two_le
    exact hp2 (by omega)
  set i := ((a - 5) * 4⁻¹ : ZMod p).val with hi
  have hip : i < p := ZMod.val_lt _
  refine ⟨2 * i, by omega, ?_⟩
  have hD : selfridgeD (2 * i) = ((4 * i + 5 : ℕ) : ℤ) := by
    unfold selfridgeD; rw [ite_eq_left (by omega)]; congr 1; ring
  rw [hD, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
  have : (((4 * i + 5 : ℕ) : ℤ) : ZMod p) = a := by
    push_cast
    rw [hi, ZMod.natCast_zmod_val]
    field_simp
    ring
  rw [this]; exact ha

theorem toNat_lt_shift (n : AzNat) : 4 * n.toNat < (1 : ℕ) <<< (n.size + 2) := by
  rw [Nat.shiftLeft_eq, one_mul, pow_add, ← size_toNat]
  have := Nat.lt_size_self n.toNat
  omega

theorem selfridgeQ_isSome_of_prime {p : AzNat} [hp : Fact (Nat.Prime p.toNat)]
    (hp2 : p.toNat ≠ 2) : (selfridgeQ p).isSome := by
  obtain ⟨j, hj, hJ⟩ := exists_selfridgeD_nonresidue hp2
  exact selfridgeQ_go_isSome hp2 _ 0 ⟨j, Nat.zero_le _, by have := toNat_lt_shift p; omega, hJ⟩

/-! ### The test -/

theorem decide_intCast_eq_zero {n : AzNat} [NeZero n.toNat] (L : ℤ) :
    decide (((L : ℤ) : AzZMod n) = 0) = true ↔ (n.toNat : ℤ) ∣ L := by
  rw [decide_eq_true_iff, ← (AzZMod.toZMod_injective (m := n)).eq_iff, AzZMod.toZMod_intCast,
    AzZMod.toZMod_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **The Lucas test** for odd `n ≥ 3`, not a square, with Selfridge's `Q`: it passes iff
`n ∣ U_{n+1}(1, Q)`. -/
theorem isLucasProbablePrime_iff {n : AzNat} (h3 : 3 ≤ n.toNat) (hodd : n.toNat % 2 = 1)
    (hsq : ¬ IsSquare n.toNat) {Q : ℤ} (hQ : selfridgeQ n = some Q) :
    isLucasProbablePrime n = true ↔ (n.toNat : ℤ) ∣ lucasU Q (n.toNat + 1) := by
  unfold isLucasProbablePrime
  rw [dite_eq_left (by omega)]
  have ht : n.testBit 0 = true := by
    rw [testBit_eq_toNat_testBit, Nat.testBit_zero]; simp [hodd]
  have hs : isSquare n = false := by
    cases h : isSquare n
    · rfl
    · exact absurd ((isSquare_eq_true_iff n).mp h) hsq
  simp only [ht, hs, Bool.true_eq_false, ↓reduceIte, hQ]
  have : NeZero n.toNat := ⟨by omega⟩
  rw [mPow_eq, omega_pow_im, show (n + 1).toNat = n.toNat + 1 by rw [toNat_add, toNat_one]]
  exact decide_intCast_eq_zero _

/-- **Every prime is a Lucas probable prime.** -/
theorem isLucasProbablePrime_of_prime {p : AzNat} (hp : Nat.Prime p.toNat) :
    isLucasProbablePrime p = true := by
  have : Fact (Nat.Prime p.toNat) := ⟨hp⟩
  by_cases hp2 : p.toNat = 2
  · unfold isLucasProbablePrime
    rw [dite_eq_left (by omega)]
    have ht : p.testBit 0 = false := by
      rw [testBit_eq_toNat_testBit, Nat.testBit_zero, hp2]; rfl
    simp [ht, hp2]
  have hodd : p.toNat % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p.toNat with h | h
    · exfalso
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1
      · omega
      · exact hp2 h1.symm
    · exact h
  have h3 : 3 ≤ p.toNat := by have := hp.two_le; omega
  have hsq : ¬ IsSquare p.toNat := fun ⟨r, hr⟩ => by
    rcases hp.eq_one_or_self_of_dvd r ⟨r, hr⟩ with h | h
    · have : p.toNat = 1 := by rw [hr, h]
      exact hp.one_lt.ne' this
    · have h2 := hp.two_le
      rw [hr] at h h2
      nlinarith
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp (selfridgeQ_isSome_of_prime hp2)
  rw [isLucasProbablePrime_iff h3 hodd hsq hQ]
  obtain ⟨j, hQj, hJ⟩ := selfridgeQ_spec hodd hQ
  refine dvd_lucasU_of_prime hp2 Q ?_
  rw [jacobiSym.legendreSym.to_jacobiSym, hQj, one_sub_four_mul]
  exact hJ

/-- **Every prime is a strong probable prime to every base.** -/
theorem isStrongProbablePrime_of_prime {p : AzNat} (hp : Nat.Prime p.toNat) (a : AzNat) :
    isStrongProbablePrime p a = true := millerRabinBase_eq_true_of_prime hp a

end Azurite.AzNat
