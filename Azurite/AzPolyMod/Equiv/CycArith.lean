/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  **Correctness of the dedicated cyclotomic arithmetic**: `reduceCyc` lands in the
  residue class of its input (`toAdjoin_reduceCyc`), hence `cycMul a b = a * b`
  (`cycMul_eq`, via the lifted `AzNat` product mapped back along `ofAzNatRingHom`),
  the wrapper `CycF` is a monoid transported from `CycT`, and the fixed-window
  power `cycPow a u = a ^ u.toNat` (`cycPow_eq`).
-/
module

public import Azurite.AzPolyMod.CycArith
public import Azurite.AzPolyMod.Equiv.Cyclotomic
public import Azurite.Algorithm.Equiv.SlidingWindowPowAzNat
public import Azurite.Algorithm.Equiv.WindowPowAzNat
public import Azurite.AzZMod.CastHom
public import Azurite.AzNat.Equiv.Size
public import Azurite.AzNat.Equiv.ShiftLeft
public import Azurite.Texts.CohenLenstra.Tables

@[expose] public section

namespace Azurite

namespace AzPolyMod

open _root_.Azurite.AzPolynomial Polynomial Finset

variable {n : AzNat} {p k : ℕ} [Fact (1 < n.toNat)] (hp : p.Prime) (hk : 0 < k)

/-- `zetaCoeff` as a difference of indicators, for `i < m`, `l < p^k`. -/
theorem zetaCoeff_eq_sub {R : Type _} [CommRing R] {i l : ℕ} (hi : i < (p - 1) * p ^ (k - 1)) :
    ((CL.zetaCoeff p k l i : ℤ) : R)
      = (if l = i then 1 else 0)
        - (if (p - 1) * p ^ (k - 1) ≤ l ∧ l % p ^ (k - 1) = i % p ^ (k - 1) then 1 else 0) := by
  unfold CL.zetaCoeff
  by_cases hl : l < (p - 1) * p ^ (k - 1)
  · have h2 : ¬ ((p - 1) * p ^ (k - 1) ≤ l ∧ l % p ^ (k - 1) = i % p ^ (k - 1)) := fun h => by omega
    rw [ite_eq_left hl, ite_eq_right h2, sub_zero]
    by_cases h : l = i
    · rw [ite_eq_left h.symm, ite_eq_left h]; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; simp
  · have h1 : ¬ l = i := by omega
    rw [ite_eq_right hl, ite_eq_right h1, zero_sub]
    by_cases h : i % p ^ (k - 1) = l % p ^ (k - 1)
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.symm⟩]; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2.symm)]; simp

include hp hk in
/-- **The additive reduction lands in the residue class of its input.** -/
theorem toAdjoin_reduceCyc (c : AzPolynomial (AzZMod n)) :
    toAdjoin (reduceCyc n p k c)
      = AdjoinRoot.mk (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) (AzPolynomial.toPoly c) := by
  have hf := monic_toPoly_cyclotomicPrimePow (AzZMod n) p k
  have hz := eval₂_root_cyclotomic_int n p k hp hk
  have hz1 := CL.pow_eq_one_of_cyclotomic hz
  set m := (p - 1) * p ^ (k - 1) with hm
  set P := p ^ (k - 1) with hP
  set N := c.coeffs.size with hN
  -- the right side as a double sum
  have hR : AdjoinRoot.mk (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) (AzPolynomial.toPoly c)
      = ∑ i ∈ range m, (∑ j ∈ range N,
          AdjoinRoot.of (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) (c.coeff j)
            * ((CL.zetaCoeff p k (j % p ^ k) i : ℤ) : _))
          * AdjoinRoot.root (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) ^ i := by
    rw [toPoly_eq_sum_coeff c le_rfl, map_sum]
    simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    have hterm : ∀ j ∈ range N,
        AdjoinRoot.of (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) (c.coeff j)
            * AdjoinRoot.root (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) ^ j
          = ∑ i ∈ range m,
            AdjoinRoot.of (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) (c.coeff j)
              * ((CL.zetaCoeff p k (j % p ^ k) i : ℤ) : _)
              * AdjoinRoot.root (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) ^ i := by
      intro j _
      have hpow : AdjoinRoot.root (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) ^ j
          = AdjoinRoot.root (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) ^ (j % p ^ k) := by
        conv_lhs => rw [← Nat.div_add_mod j (p ^ k)]
        rw [pow_add, pow_mul, hz1, one_pow, one_mul]
      rw [hpow, ← CL.sum_zetaCoeff hp hk hz (Nat.mod_lt _ (pow_pos hp.pos k)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  rw [hR, reduceCyc, toAdjoin_ofCoeffFn hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m := Finset.mem_range.mp hi
  congr 1
  simp only [map_sub, map_sum]
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ j ∈ range N,
      AdjoinRoot.of (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) (c.coeff j)
          * ((CL.zetaCoeff p k (j % p ^ k) i : ℤ) : _)
      = (if j % p ^ k = i then
          AdjoinRoot.of (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) (c.coeff j) else 0)
        - (if m ≤ j % p ^ k ∧ j % p ^ k % P = i % P then
          AdjoinRoot.of (AzPolynomial.toPoly (cyclotomicPrimePow (AzZMod n) p k)) (c.coeff j) else 0) := by
    intro j _
    rw [zetaCoeff_eq_sub (k := k) hi', mul_sub, mul_ite, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]

/-- Reducing the coefficients is mapping the polynomial along `ofAzNatRingHom`. -/
theorem toPoly_reduceCoeffs (P : AzPolynomial AzNat) :
    AzPolynomial.toPoly (reduceCoeffs n P)
      = (AzPolynomial.toPoly P).map (AzZMod.ofAzNatRingHom (m := n)) := by
  rw [reduceCoeffs, toPoly_normalize_ofFn _ (fun j => AzZMod.ofAzNat n (P.coeff j)),
    toPoly_eq_sum_coeff P le_rfl, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  rfl

/-- An entry of `Array.modify`. -/
theorem getD_modify_azNat (acc : Array AzNat) (k i : ℕ) (g : AzNat → AzNat) (hi : i < acc.size) :
    (acc.modify k g).getD i 0 = if k = i then g (acc.getD i 0) else acc.getD i 0 := by
  have hs : i < (acc.modify k g).size := by rw [Array.size_modify]; exact hi
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs,
    Array.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some, Array.getElem_modify]

theorem getD_replicate_azNat (m i : ℕ) : (Array.replicate m (0 : AzNat)).getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl

theorem getD_map_of_lt {α : Type _} [Zero α] (a : Array AzNat) (g : AzNat → α) (t : ℕ)
    (h : t < a.size) : (a.map g).getD t 0 = g (a.getD t 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem h]
  rfl

theorem size_foldAdd (f : ℕ → AzNat) (keep : ℕ → Bool) (key : ℕ → ℕ) (N : ℕ)
    (acc : Array AzNat) : (foldAdd f keep key N acc).size = acc.size := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [foldAdd, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      at ih ⊢
    split <;> simp only [Array.size_modify, ih]

/-- **The buckets of `foldAdd`.** -/
theorem getD_foldAdd (f : ℕ → AzNat) (keep : ℕ → Bool) (key : ℕ → ℕ) (N : ℕ)
    (acc : Array AzNat) (i : ℕ) (hi : i < acc.size) :
    (foldAdd f keep key N acc).getD i 0
      = acc.getD i 0 + ∑ j ∈ (Finset.range N).filter (fun j => keep j = true ∧ key j = i), f j := by
  rw [Finset.sum_filter]
  induction N with
  | zero => simp [foldAdd]
  | succ N ih =>
    have hs : i < (foldAdd f keep key N acc).size := by rw [size_foldAdd]; exact hi
    have e : foldAdd f keep key (N + 1) acc =
        if keep N then (foldAdd f keep key N acc).modify (key N) (· + f N)
        else foldAdd f keep key N acc := by
      simp only [foldAdd, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, Finset.sum_range_succ]
    by_cases hk : keep N = true
    · simp only [hk, ↓reduceIte, true_and]
      rw [getD_modify_azNat _ _ _ _ hs, ih]
      by_cases hki : key N = i
      · simp only [hki, ↓reduceIte]; ring
      · simp only [hki, ↓reduceIte, add_zero]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, false_and, ih, add_zero]

theorem coeff_of_size_le {R : Type _} [Semiring R] (q : AzPolynomial R) (j : ℕ)
    (h : q.coeffs.size ≤ j) : q.coeff j = 0 := by
  simp [AzPolynomial.coeff, h]

/-- A coefficient of `reduceCoeffs`. -/
theorem coeff_reduceCoeffs (Pol : AzPolynomial AzNat) (j : ℕ) :
    (reduceCoeffs n Pol).coeff j = AzZMod.ofAzNat n (Pol.coeff j) := by
  rw [reduceCoeffs, coeff_normalize, Array.getElem?_ofFn]
  by_cases hj : j < Pol.coeffs.size
  · simp only [hj, ↓reduceDIte, Option.getD_some]
  · simp only [hj, ↓reduceDIte, Option.getD_none]
    rw [coeff_of_size_le Pol j (by omega)]
    exact (map_zero (AzZMod.ofAzNatRingHom (m := n))).symm

theorem sum_filter_range_extend {M : Type _} [AddCommMonoid M] (g : ℕ → M) (q : ℕ → Prop)
    [DecidablePred q] (a b : ℕ) (hab : a ≤ b) (hz : ∀ j, a ≤ j → g j = 0) :
    ∑ j ∈ (Finset.range a).filter q, g j = ∑ j ∈ (Finset.range b).filter q, g j := by
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, hj.2⟩
  · intro j hj hn
    simp only [Finset.mem_filter, Finset.mem_range] at hj hn
    exact hz j (by by_contra h; exact hn ⟨by omega, hj.2⟩)

/-- A filtered sum of the coefficients of `reduceCoeffs` is the reduced sum over `AzNat`. -/
theorem sum_coeff_reduceCoeffs (Pol : AzPolynomial AzNat) (q : ℕ → Prop) [DecidablePred q] :
    ∑ j ∈ (Finset.range (reduceCoeffs n Pol).coeffs.size).filter q, (reduceCoeffs n Pol).coeff j
      = AzZMod.ofAzNat n (∑ j ∈ (Finset.range Pol.coeffs.size).filter q, Pol.coeff j) := by
  rw [sum_filter_range_extend _ q _ (Pol.coeffs.size + (reduceCoeffs n Pol).coeffs.size)
      (by omega) (fun j hj => coeff_of_size_le _ j hj),
    sum_filter_range_extend Pol.coeff q _ (Pol.coeffs.size + (reduceCoeffs n Pol).coeffs.size)
      (by omega) (fun j hj => coeff_of_size_le _ j hj)]
  rw [show AzZMod.ofAzNat n (∑ j ∈ (Finset.range (Pol.coeffs.size
      + (reduceCoeffs n Pol).coeffs.size)).filter q, Pol.coeff j)
      = ∑ j ∈ (Finset.range (Pol.coeffs.size + (reduceCoeffs n Pol).coeffs.size)).filter q,
        AzZMod.ofAzNat n (Pol.coeff j) from map_sum (AzZMod.ofAzNatRingHom (m := n)) _ _]
  exact Finset.sum_congr rfl fun j _ => coeff_reduceCoeffs Pol j

theorem redPre_eq (c : AzNat.DivPrecomputed) (hc : c = AzNat.DivPrecomputed.make n) (x : AzNat) :
    redPre n c hc x = AzZMod.ofAzNat n x := by
  subst hc
  exact AzZMod.ext (AzNat.DivPrecomputed.mod_eq n x)

/-- **The offset is minus the negative sum modulo `n`.** -/
theorem ofAzNat_negOffset (neg : AzNat) :
    AzZMod.ofAzNat n (negOffset n neg) = -AzZMod.ofAzNat n neg := by
  have hn : 1 < n.toNat := Fact.out
  set t := neg.size + 1 - n.size with ht
  have hsh : (n <<< t).toNat = n.toNat * 2 ^ t := AzNat.toNat_shiftLeft n t
  -- `n·2^t > neg` from the bit lengths
  have hM : neg.toNat ≤ (n <<< t).toNat := by
    rw [hsh]
    have h1 : neg.toNat < 2 ^ neg.size := by
      rw [← AzNat.size_toNat]; exact Nat.lt_size_self _
    have hs : 0 < n.size := by rw [← AzNat.size_toNat]; exact Nat.size_pos.mpr (by omega)
    have h2 : 2 ^ (n.size - 1) ≤ n.toNat := by
      by_contra h
      push Not at h
      have := (Nat.size_le).mpr h
      rw [AzNat.size_toNat] at this
      omega
    have h3 : 2 ^ neg.size ≤ 2 ^ (n.size - 1) * 2 ^ t := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (n.size - 1) * 2 ^ t ≤ n.toNat * 2 ^ t := Nat.mul_le_mul_right _ h2
    omega
  have hsum : negOffset n neg + neg = n <<< t := by
    apply AzNat.toNat_injective
    rw [AzNat.toNat_add, negOffset, AzNat.toNat_sub, ← ht]
    omega
  have h0 : AzZMod.ofAzNat n (n <<< t) = 0 := by
    apply AzZMod.toZMod_injective
    rw [AzZMod.toZMod_ofAzNat, hsh, AzZMod.toZMod_zero]
    push_cast
    rw [ZMod.natCast_self, zero_mul]
  have hadd : AzZMod.ofAzNat n (negOffset n neg) + AzZMod.ofAzNat n neg = 0 := by
    rw [← h0, ← hsum]
    exact (map_add (AzZMod.ofAzNatRingHom (m := n)) _ _).symm
  exact eq_neg_of_add_eq_zero_left hadd

/-- **The one-pass reduction is the additive reduction of the reduced coefficients.** -/
theorem reduceCycNat_eq (hp0 : 0 < p) (Pol : AzPolynomial AzNat) :
    reduceCycNat n p k Pol = reduceCyc n p k (reduceCoeffs n Pol) := by
  have hP : 0 < p ^ (k - 1) := pow_pos hp0 _
  unfold reduceCycNat reduceCycNatWith cycFinish reduceCyc
  simp only [ofCoeffFn]
  congr 3
  funext i
  have hi := i.isLt
  -- the offsets of the negative sums
  have hneg : ((foldAdd Pol.coeff (fun j => decide ((p - 1) * p ^ (k - 1) ≤ j % p ^ k))
      (fun j => j % p ^ k % p ^ (k - 1)) Pol.coeffs.size (Array.replicate (p ^ (k - 1)) 0)).map
        (negOffset n)).getD (i % p ^ (k - 1)) 0
      = negOffset n
        ((foldAdd Pol.coeff (fun j => decide ((p - 1) * p ^ (k - 1) ≤ j % p ^ k))
          (fun j => j % p ^ k % p ^ (k - 1)) Pol.coeffs.size
          (Array.replicate (p ^ (k - 1)) 0)).getD (i % p ^ (k - 1)) 0) := by
    have hlt : i % p ^ (k - 1) < (foldAdd Pol.coeff
        (fun j => decide ((p - 1) * p ^ (k - 1) ≤ j % p ^ k))
        (fun j => j % p ^ k % p ^ (k - 1)) Pol.coeffs.size
        (Array.replicate (p ^ (k - 1)) 0)).size := by
      rw [size_foldAdd, Array.size_replicate]; exact Nat.mod_lt _ hP
    exact getD_map_of_lt _ _ _ hlt
  have hadd : ∀ a b : AzNat,
      AzZMod.ofAzNat n (a + b) = AzZMod.ofAzNat n a + AzZMod.ofAzNat n b :=
    fun a b => map_add (AzZMod.ofAzNatRingHom (m := n)) a b
  rw [hneg, redPre_eq, hadd, ofAzNat_negOffset, ← sub_eq_add_neg,
    getD_foldAdd _ _ _ _ _ _ (by rw [Array.size_replicate]; exact hi),
    getD_foldAdd _ _ _ _ _ _ (by rw [Array.size_replicate]; exact Nat.mod_lt _ hP),
    sum_coeff_reduceCoeffs, sum_coeff_reduceCoeffs]
  simp only [getD_replicate_azNat, zero_add]
  congr 2
  refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by simp only [decide_eq_true_eq]; omega, h⟩

/-- The lifted coefficients map back to the original polynomial. -/
theorem toPoly_map_liftNat (a : CycT n p k) :
    (AzPolynomial.toPoly (liftNat n p k a)).map (AzZMod.ofAzNatRingHom (m := n))
      = AzPolynomial.toPoly a.val := by
  rw [liftNat, toPoly_normalize_ofFn _ (fun j => (a.val.coeff j).val), Polynomial.map_sum,
    toPoly_eq_sum_coeff a.val le_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  congr 2
  exact AzZMod.ofAzNat_val _

include hp hk in
/-- **The dedicated multiplication is the ring multiplication.** -/
theorem cycMul_eq (a b : CycT n p k) : cycMul n p k a b = a * b := by
  apply toAdjoin_injective (monic_toPoly_cyclotomicPrimePow (AzZMod n) p k)
    (monic_toPoly_cyclotomicPrimePow (AzZMod n) p k).ne_zero
  rw [cycMul, reduceCycNat_eq hp.pos, toAdjoin_reduceCyc hp hk, toPoly_reduceCoeffs, toPoly_mul,
    Polynomial.map_mul,
    toPoly_map_liftNat, toPoly_map_liftNat, map_mul, toAdjoin_mul
    (monic_toPoly_cyclotomicPrimePow (AzZMod n) p k) (monic_toPoly_cyclotomicPrimePow (AzZMod n) p k).ne_zero]
  rfl

include hp hk in
/-- The wrapper is a monoid, transported from `CycT` (its multiplication being `cycMul`). -/
@[instance_reducible] noncomputable def cycFMonoid : Monoid (CycF n p k) :=
  Function.Injective.monoid (ofF n p k) (fun _ _ h => h) rfl (fun _ _ => cycMul_eq hp hk _ _)
    (fun _ _ => rfl)

include hp hk in
/-- **`cycPow` is the monoid power.** -/
theorem cycPow_eq (a : CycT n p k) (u : AzNat) : cycPow n p k a u = a ^ u.toNat := by
  let := cycFMonoid (n := n) hp hk
  exact Azurite.windowPowAzNat_eq_pow (toF n p k a) u

end AzPolyMod

end Azurite
