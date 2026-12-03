/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.DivPrecomputed
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Div.Classic
public import Azurite.AzNat.Equiv.Div.Newton

@[expose] public section

/-!
# Correctness of division with precomputed divisor data

Each branch of `DivPrecomputed.divMod` is the corresponding branch of `divModClassic` or of
`divModNewton` with the stored data unfolded (`rfl`), so the results meet the division
specification, and hence equal `divMod U V` (`eq_divMod_of_spec`); the quotient-only and
remainder-only variants are its components (`modLimbLoop_eq` for a one-limb remainder).
-/

namespace Azurite.AzNat

/-- `divModUInt64Pre` with the data of `v` is `divModUInt64`. -/
theorem divModUInt64Pre_eq (U : AzNat) (v : UInt64) (hv : v ≠ 0) :
    divModUInt64Pre U v (v <<< UInt64.ofNat (UInt64.leadingZeros v))
      (UInt64.reciprocal (v <<< UInt64.ofNat (UInt64.leadingZeros v))
        (UInt64.two_pow_63_le_toNat_shiftLeft_leadingZeros v hv))
      (UInt64.leadingZeros v) (UInt64.leadingZeros_le v hv) = divModUInt64 U v hv := by
  unfold divModUInt64Pre divModUInt64 divModLimb
  rfl

/-- The quotient-only variant is the first component. -/
theorem DivPrecomputed.div_eq_divMod_fst (c : DivPrecomputed) (U : AzNat) :
    c.div U = (c.divMod U).1 := by
  cases c <;> simp only [div, divMod] <;> split_ifs <;> rfl

/-- The remainder-only variant is the second component. -/
theorem DivPrecomputed.mod_eq_divMod_snd (c : DivPrecomputed) (U : AzNat) :
    c.mod U = (c.divMod U).2 := by
  cases c with
  | limb1 v d' inv k hk =>
    simp only [mod, divMod, divModUInt64Pre]
    by_cases h0 : U.limbs.size = 0
    · simp only [h0, ↓reduceDIte]
    by_cases h1 : U.limbs.size = 1
    · simp only [h1, ↓reduceDIte]; rfl
    simp only [h0, h1, ↓reduceDIte, modLimbPre]
    rw [modLimbLoop_eq _ _ _ hk U.limbs 0 _ U.limbs _ _ _ (fun _ _ => rfl)]
  | zero => rfl
  | limb2 => simp only [mod, divMod]; split_ifs <;> rfl
  | multi => simp only [mod, divMod]; split_ifs <;> rfl

/-- A pair with the division specification is `divMod`. -/
theorem eq_divMod_of_spec (U V : AzNat) (p : AzNat × AzNat) (hV : V.toNat ≠ 0)
    (h1 : p.1.toNat * V.toNat + p.2.toNat = U.toNat) (h2 : p.2.toNat < V.toNat) :
    p = divMod U V := by
  obtain ⟨h1', h2'⟩ := divMod_toNat U V
  have hpos : 0 < V.toNat := Nat.pos_of_ne_zero hV
  have hdiv : ∀ Q R : AzNat, Q.toNat * V.toNat + R.toNat = U.toNat → R.toNat < V.toNat →
      Q.toNat = U.toNat / V.toNat ∧ R.toNat = U.toNat % V.toNat := by
    intro Q R h hlt
    have h_eq : U.toNat = R.toNat + Q.toNat * V.toNat := by omega
    constructor
    · rw [h_eq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
    · rw [h_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  obtain ⟨hq1, hr1⟩ := hdiv _ _ h1 h2
  obtain ⟨hq2, hr2⟩ := hdiv _ _ h1' (h2' hV)
  exact Prod.ext (toNat_injective (hq1.trans hq2.symm)) (toNat_injective (hr1.trans hr2.symm))

/-- **Division with precomputed data is division.** -/
theorem DivPrecomputed.divMod_eq (V U : AzNat) :
    (make V).divMod U = AzNat.divMod U V := by
  by_cases h0V : V.limbs.size = 0
  · have : make V = .zero := by unfold make; simp only [h0V, ↓reduceDIte]
    rw [this, divMod]
    unfold AzNat.divMod
    rw [divModWith_of_size_zero _ _ _ h0V]
  have hV : V.toNat ≠ 0 := fun h => h0V ((toNat_eq_zero_iff V).mp h)
  -- the classical or the Newton result
  suffices hs : (make V).divMod U = divModClassic divDispatchThreshold U V ∨
      (make V).divMod U = divModNewton reciprocalBaseThreshold newtonFFTThreshold shortProductBase
        U V by
    rcases hs with h | h
    · obtain ⟨h1, h2⟩ := divModClassic_toNat divDispatchThreshold U V
      rw [h]; exact eq_divMod_of_spec U V _ hV h1 (h2 hV)
    · obtain ⟨h1, h2⟩ := divModNewton_toNat reciprocalBaseThreshold newtonFFTThreshold
        shortProductBase (by decide) (by decide) U V
      rw [h]; exact eq_divMod_of_spec U V _ hV h1 (h2 hV)
  unfold make
  simp only [h0V, ↓reduceDIte]
  by_cases h1V : V.limbs.size = 1
  · left
    unfold divModClassic
    simp only [h1V, ↓reduceDIte, divMod]
    rfl
  simp only [h1V, ↓reduceDIte]
  by_cases h2V : V.limbs.size = 2
  · left
    unfold divModClassic
    simp only [h2V, ↓reduceDIte, divMod]
    by_cases hUV : U.limbs.size < 2
    · simp only [hUV, ↓reduceIte, ↓reduceDIte]; rfl
    by_cases hlt : U < V
    · simp only [hUV, hlt, ↓reduceIte, ↓reduceDIte]; rfl
    simp only [hUV, hlt, ↓reduceIte, ↓reduceDIte]
    rfl
  simp only [h2V, ↓reduceDIte, divMod]
  by_cases hUV : U.limbs.size < V.limbs.size
  · left
    unfold divModClassic
    simp only [h0V, h1V, hUV, ↓reduceDIte]
  by_cases hlt : U < V
  · left
    unfold divModClassic
    simp only [h0V, h1V, hUV, hlt, ↓reduceDIte, ↓reduceIte]
  simp only [hUV, hlt, ↓reduceDIte, ↓reduceIte]
  by_cases hN : useNewtonDivPre U.limbs.size V.limbs.size = true
  · right
    simp only [hN, ↓reduceIte]
    unfold divModNewton newtonDivBlocksDispatch
    simp only [h0V, ↓reduceIte]
    rfl
  · left
    simp only [hN, Bool.false_eq_true, ↓reduceIte]
    unfold divModClassic
    simp only [h0V, h1V, hUV, hlt, h2V, ↓reduceIte, ↓reduceDIte]
    rfl

/-- **Quotient with precomputed data.** -/
theorem DivPrecomputed.div_eq (V U : AzNat) : (make V).div U = U / V := by
  rw [div_eq_divMod_fst, divMod_eq]
  exact (AzNat.div_eq_divMod_fst U V).symm

/-- **Remainder with precomputed data.** -/
theorem DivPrecomputed.mod_eq (V U : AzNat) : (make V).mod U = U % V := by
  rw [mod_eq_divMod_snd, divMod_eq]
  exact (AzNat.mod_eq_divMod_snd U V).symm

/-- The value of the quotient. -/
@[simp] theorem DivPrecomputed.toNat_div (V U : AzNat) :
    ((make V).div U).toNat = U.toNat / V.toNat := by
  rw [div_eq, AzNat.toNat_div]

/-- The value of the remainder. -/
@[simp] theorem DivPrecomputed.toNat_mod (V U : AzNat) :
    ((make V).mod U).toNat = U.toNat % V.toNat := by
  rw [mod_eq, AzNat.toNat_mod]

end Azurite.AzNat
