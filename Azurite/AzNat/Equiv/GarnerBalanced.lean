/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.GarnerBalanced
public import Azurite.AzNat.Equiv.Garner
public import Azurite.AzNat.Equiv.CompareDouble
public import Azurite.AzInt.Equiv.Add
public import Azurite.AzInt.Equiv.BalancedMod

@[expose] public section

/-!
# Correctness of the balanced CRT representative

With `P = ∏ mᵢ` on positive, pairwise coprime moduli and `g` the Garner representative in
`[0, P)`:

* `toInt_garnerBalanced`: the result is `g` if `2g ≤ P` and `g − P` otherwise;
* `garnerBalanced_bounds`: `−P < 2x ≤ P`, i.e. `−P/2 < x ≤ P/2`;
* `garnerBalanced_modEq`: `x ≡ nᵢ (mod mᵢ)`;
* `eq_garnerBalanced_of_modEq`: any integer with these two properties is the result.
-/

namespace Azurite.AzNat

theorem toInt_balanceBelow (x P : AzNat) (h : x.toNat < P.toNat) :
    (balanceBelow x P).toInt
      = if 2 * x.toNat ≤ P.toNat then (x.toNat : ℤ) else (x.toNat : ℤ) - P.toNat := by
  unfold balanceBelow
  rw [cmpDouble_eq_compare_toNat]
  rcases Nat.lt_trichotomy P.toNat (2 * x.toNat) with hl | he | hg
  · rw [Nat.compare_eq_lt.mpr hl, ite_eq_right (by omega)]
    have hne : P - x ≠ 0 := fun h0 => by
      have := congrArg toNat h0
      rw [toNat_sub, toNat_zero] at this
      omega
    rw [AzInt.toInt_mkNorm_false _ hne, toNat_sub]
    push_cast [Nat.cast_sub h.le]
    ring
  · rw [Nat.compare_eq_eq.mpr he, ite_eq_left (by omega), AzInt.toInt_mkNorm_true]
  · rw [Nat.compare_eq_gt.mpr hg, ite_eq_left (by omega), AzInt.toInt_mkNorm_true]

theorem toNat_list_prod (ms : List AzNat) : (ms.prod).toNat = (ms.map toNat).prod := by
  have h := map_list_prod toNatRingHom ms
  rwa [show ⇑toNatRingHom = toNat from funext fun _ => rfl] at h

/-- **The value**: `g` if `2g ≤ P`, otherwise `g − P`, with `g` the Garner representative. -/
theorem toInt_garnerBalanced (ms ns : List AzNat)
    (hpos : ∀ m ∈ ms, 0 < m.toNat)
    (hco : (ms.map toNat).Pairwise Nat.Coprime) :
    (garnerBalanced ms ns).toInt
      = if 2 * (garner ms ns).toNat ≤ (ms.map toNat).prod then ((garner ms ns).toNat : ℤ)
        else ((garner ms ns).toNat : ℤ) - (ms.map toNat).prod := by
  match ms, ns with
  | [], _ => cases ns <;> rfl
  | m₀ :: ms', [] => simp [garnerBalanced, garner]
  | m₀ :: ms', n₀ :: ns' =>
    have hlt := garner_lt (m₀ :: ms') (n₀ :: ns') hpos hco
    show (balanceBelow (garner (m₀ :: ms') (n₀ :: ns')) (m₀ :: ms').prod).toInt = _
    rw [toInt_balanceBelow _ _ (by rwa [toNat_list_prod]), toNat_list_prod]

/-- **The bounds**: `−P < 2x ≤ P`. -/
theorem garnerBalanced_bounds (ms ns : List AzNat)
    (hpos : ∀ m ∈ ms, 0 < m.toNat)
    (hco : (ms.map toNat).Pairwise Nat.Coprime) :
    -((ms.map toNat).prod : ℤ) < 2 * (garnerBalanced ms ns).toInt ∧
      2 * (garnerBalanced ms ns).toInt ≤ (ms.map toNat).prod := by
  have hlt := garner_lt ms ns hpos hco
  rw [toInt_garnerBalanced ms ns hpos hco]
  split_ifs with h <;> constructor <;> omega

/-- **The residues**: `x ≡ nᵢ (mod mᵢ)`. -/
theorem garnerBalanced_modEq (ms ns : List AzNat)
    (hpos : ∀ m ∈ ms, 0 < m.toNat)
    (hco : (ms.map toNat).Pairwise Nat.Coprime) :
    ∀ p ∈ ms.zip ns, (garnerBalanced ms ns).toInt ≡ p.2.toNat [ZMOD p.1.toNat] := by
  intro p hp
  have hg' : ((garner ms ns).toNat : ℤ) ≡ p.2.toNat [ZMOD p.1.toNat] :=
    Int.natCast_modEq_iff.mpr (garner_modEq ms ns hpos hco p hp)
  rw [toInt_garnerBalanced ms ns hpos hco]
  split_ifs
  · exact hg'
  · have hdvd : (p.1.toNat : ℤ) ∣ ((ms.map toNat).prod : ℤ) := by
      have : p.1 ∈ ms := (List.of_mem_zip hp).1
      exact_mod_cast List.dvd_prod (List.mem_map_of_mem this)
    exact (Int.ModEq.sub_right _ hg').trans
      (by
        have := (Int.modEq_zero_iff_dvd.mpr hdvd)
        calc ((p.2.toNat : ℤ) - ((ms.map toNat).prod : ℤ)) ≡ p.2.toNat - 0 [ZMOD p.1.toNat] :=
              Int.ModEq.sub_left _ this
          _ = p.2.toNat := sub_zero _)

/-- **Uniqueness**: an integer `t` with `−P < 2t ≤ P` and `t ≡ nᵢ (mod mᵢ)` for every `i` is the
result. -/
theorem eq_garnerBalanced_of_modEq (ms ns : List AzNat)
    (hpos : ∀ m ∈ ms, 0 < m.toNat)
    (hco : (ms.map toNat).Pairwise Nat.Coprime)
    (hlen : ms.length ≤ ns.length) {t : ℤ}
    (h1 : -((ms.map toNat).prod : ℤ) < 2 * t) (h2 : 2 * t ≤ (ms.map toNat).prod)
    (ht : ∀ p ∈ ms.zip ns, t ≡ p.2.toNat [ZMOD p.1.toNat]) :
    t = (garnerBalanced ms ns).toInt := by
  set P := (ms.map toNat).prod with hP
  have hP0 : 0 < P := List.prod_pos fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact hpos m hm
  have hP0' : (P : ℤ) ≠ 0 := by exact_mod_cast hP0.ne'
  -- the representative `u` of `t` in `[0, P)` is the Garner representative
  set u := t % P with hu
  have hu0 : 0 ≤ u := Int.emod_nonneg _ hP0'
  have huP : u < P := Int.emod_lt_of_pos _ (by exact_mod_cast hP0)
  have hgu : u.toNat = (garner ms ns).toNat := by
    refine eq_garner_of_modEq ms ns hpos hco hlen (by omega) fun p hp => ?_
    have hdvd : (p.1.toNat : ℤ) ∣ (P : ℤ) := by
      have : p.1 ∈ ms := (List.of_mem_zip hp).1
      exact_mod_cast List.dvd_prod (List.mem_map_of_mem this)
    have h3 : u ≡ t [ZMOD p.1.toNat] := Int.emod_emod_of_dvd t hdvd
    have h4 : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu0
    exact Int.natCast_modEq_iff.mp (by rw [h4]; exact h3.trans (ht p hp))
  have hm : t ≡ ((garner ms ns).toNat : ℤ) [ZMOD (ms.prod).toNat] := by
    rw [toNat_list_prod, ← hP, ← hgu, Int.toNat_of_nonneg hu0]
    exact (Int.mod_modEq t P).symm
  have hy : (ms.prod).toNat ≠ 0 := by rw [toNat_list_prod]; exact hP0.ne'
  rw [eq_toInt_balancedMod (garner ms ns) ms.prod t hy hm (by rw [toNat_list_prod]; exact h1)
      (by rw [toNat_list_prod]; exact h2),
    toInt_balancedMod, toInt_garnerBalanced ms ns hpos hco, toNat_list_prod,
    Nat.mod_eq_of_lt (garner_lt ms ns hpos hco)]
