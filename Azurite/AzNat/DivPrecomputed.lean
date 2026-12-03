/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Div
public import Azurite.AzNat.BlockRem

@[expose] public section

/-!
# Division with precomputed divisor data

`DivPrecomputed.make V` computes, once, what every division by `V` needs before it reads the
dividend (Malachite's `div_mod_precomputed`):

* one limb: the shift `k = leadingZeros v`, `d' = v <<< k` and its reciprocal (Möller–Granlund
  Algorithm 7), so `divMod`/`div` run the `div2By1` loop directly and `mod` uses `modLimbPre`;
* two limbs: the normalized `(d₁, d₀)` and its 3-by-2 reciprocal;
* `n ≥ 3` limbs: the normalized copy `VBuf` for the classical (schoolbook and
  divide-and-conquer) division, and, as `Thunk`s computed on first use, the Newton reciprocal of
  `V <<< kN` (MCA Algorithm 3.5) and the FFT-range Barrett cache, for Newton–Barrett division
  (`useNewtonDivPre` decides per dividend).

`DivPrecomputed.divMod_eq`, `div_eq`, `mod_eq` (in `Equiv/DivPrecomputed`): the results are
`divMod U V`, `U / V`, `U % V`.
-/

namespace Azurite.AzNat

/-- `divModUInt64` with the divisor's normalization (`d' = v <<< k`, `k = leadingZeros v`) and
reciprocal `inv` of `d'` given. -/
def divModUInt64Pre (U : AzNat) (v d' inv : UInt64) (k : Nat) (hk : k ≤ 63) : AzNat × UInt64 :=
  if h0 : U.limbs.size = 0 then (0, 0)
  else if h1 : U.limbs.size = 1 then
    have h_pos : 0 < U.limbs.size := by rw [h1]; decide
    let qr := UInt64.divMod (U.limbs[0]'h_pos) v
    (ofLimbs #[qr.1], qr.2)
  else
    let len := U.limbs.size - 0
    let r0 : UInt64 :=
      if k = 0 then 0
      else if hlen0 : len = 0 then 0
      else
        have h_top : U.limbs.size - 1 < U.limbs.size := by omega
        U.limbs[U.limbs.size - 1]'h_top >>> UInt64.ofNat (64 - k)
    let res := divModLimb.go d' inv k hk U.limbs 0 len r0 (by omega)
    (ofLimbs res.1, res.2 >>> UInt64.ofNat k)

/-- **Data of a divisor, computed once for several divisions** (Malachite's
`div_mod_precomputed`): the normalization and reciprocal of a one- or two-limb divisor, the
normalized copy of a longer one, and — computed on first use — its Newton reciprocal and the
cached transforms of Barrett's step. -/
inductive DivPrecomputed where
  /-- The divisor `0`. -/
  | zero
  /-- A one-limb divisor `v`: `d' = v <<< k` normalized, `inv` its reciprocal. -/
  | limb1 (v d' inv : UInt64) (k : Nat) (hk : k ≤ 63)
  /-- A two-limb divisor `V`, normalized to `(d₁, d₀)` by `k`, with the 3-by-2 reciprocal. -/
  | limb2 (V : AzNat) (k : Nat) (hk : k ≤ 63) (d₁ d₀ rv : UInt64)
  /-- A divisor `V` of `n ≥ 3` limbs: `VBuf` normalized by `k`; for Newton–Barrett division
  the shift `kN`, `V' = V <<< kN`, the reciprocal `X` and the Barrett cache, as thunks. -/
  | multi (V : AzNat) (n k : Nat) (hk : k ≤ 63) (VBuf : Array UInt64) (hsz : VBuf.size = n)
      (hn : 3 ≤ n) (hnorm : 2 ^ 63 ≤ (VBuf[0 + n - 1]'(by omega)).toNat) (kN : Nat)
      (V' : Thunk AzNat) (X : Thunk AzNat) (cache : Thunk BarrettCache)

instance : Inhabited DivPrecomputed := ⟨.zero⟩

/-- The data of `V`. -/
def DivPrecomputed.make (V : AzNat) : DivPrecomputed :=
  if h0V : V.limbs.size = 0 then .zero
  else if h1V : V.limbs.size = 1 then
    have hV0 : 0 < V.limbs.size := by omega
    let v := V.limbs[0]'hV0
    have hv : v ≠ 0 := by
      intro hv0
      apply V.last_ne_zero
      rw [Array.back?_eq_getElem?]
      rw [show V.limbs.size - 1 = 0 from by omega]
      rw [Array.getElem?_eq_getElem hV0]
      exact congrArg some hv0
    let k := UInt64.leadingZeros v
    let d' := v <<< UInt64.ofNat k
    .limb1 v d' (UInt64.reciprocal d' (UInt64.two_pow_63_le_toNat_shiftLeft_leadingZeros v hv)) k
      (UInt64.leadingZeros_le v hv)
  else
    let n := V.limbs.size
    have h_top_lt : n - 1 < V.limbs.size := by omega
    have h_n2_lt : n - 2 < V.limbs.size := by omega
    have h_lo_lt : 0 < V.limbs.size := by omega
    let topB := V.limbs[n - 1]'h_top_lt
    have h_topB_ne : topB ≠ 0 := by
      intro h
      apply V.last_ne_zero
      rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem h_top_lt]
      exact congrArg some h
    let k := UInt64.leadingZeros topB
    have hk_le : k ≤ 63 := UInt64.leadingZeros_le topB h_topB_ne
    let kU : UInt64 := UInt64.ofNat k
    let carryToTop : UInt64 :=
      if hk0 : k = 0 then 0
      else V.limbs[n - 2]'h_n2_lt >>> UInt64.ofNat (64 - k)
    let d_top : UInt64 := (topB <<< kU) ||| carryToTop
    have h_d_top_ge : 2 ^ 63 ≤ d_top.toNat := by
      have h_shl_ge : 2 ^ 63 ≤ (topB <<< kU).toNat :=
        UInt64.two_pow_63_le_toNat_shiftLeft_leadingZeros topB h_topB_ne
      show 2 ^ 63 ≤ ((topB <<< kU) ||| carryToTop).toNat
      rw [UInt64.toNat_or]
      exact Nat.le_trans h_shl_ge Nat.left_le_or
    if _h2V : n = 2 then
      let d0 : UInt64 := V.limbs[0]'h_lo_lt <<< kU
      .limb2 V k hk_le d_top d0 (UInt64.reciprocal3By2 d_top d0 h_d_top_ge)
    else
      have h_n_ge_3 : 3 ≤ n := by omega
      let VBufRaw : Array UInt64 :=
        if hk0 : k = 0 then V.limbs
        else
          have hk_lb : 1 ≤ k := by omega
          (shiftLimbsLeft V.limbs 0 (n - 1) k (by omega) (by omega) hk_lb hk_le).1
      have h_VBufRaw_size : VBufRaw.size = n := by
        show (if hk0 : k = 0 then V.limbs else _).size = n
        split_ifs with hk0
        · rfl
        · rw [shiftLimbsLeft_size]
      have h_top_in_raw : n - 1 < VBufRaw.size := by rw [h_VBufRaw_size]; omega
      let VBuf : Array UInt64 := VBufRaw.set (n - 1) d_top h_top_in_raw
      have h_VBuf_size : VBuf.size = n := by
        show (VBufRaw.set _ _ _).size = n
        rw [Array.size_set]; exact h_VBufRaw_size
      have h_VBuf_norm :
          2 ^ 63 ≤ (VBuf[0 + n - 1]'(by rw [h_VBuf_size]; omega)).toNat := by
        have h_eq : VBuf[0 + n - 1]'(by rw [h_VBuf_size]; omega) = d_top := by
          show (VBufRaw.set (n - 1) d_top h_top_in_raw)[0 + n - 1] = d_top
          rw [Array.getElem_set]
          rw [ite_eq_left (show (n - 1 : Nat) = 0 + n - 1 from by omega)]
        rw [h_eq]; exact h_d_top_ge
      let kN := 64 * n - V.size
      let V' : Thunk AzNat := Thunk.mk fun _ => V <<< kN
      let X : Thunk AzNat :=
        Thunk.mk fun _ => approxReciprocal reciprocalBaseThreshold newtonFFTThreshold V'.get n
      .multi V n k hk_le VBuf h_VBuf_size h_n_ge_3 h_VBuf_norm kN V' X
        (Thunk.mk fun _ => mkBarrettCache n V'.get X.get)

/-- When to use Newton–Barrett division for an `m`-limb dividend and an `n`-limb divisor
whose reciprocal is precomputed: from 256 divisor limbs and a dividend `≥ 1.5×`, and from 512
and `≥ 1.25×`.  Measured 2026-12-02 (`az_nat_div_precomputed_newton`, classical time / Newton
time): 256 limbs 1.03–1.10 at `1.5×`–`8×` (0.89 at `1.375×`); 512: 1.04–1.15 from `1.125×`;
1024: 1.12–1.36 from `1.25×` (0.98 at `1.125×`); 2048: 1.24–2.17; 4096: 1.01 at `1.25×`,
1.33–1.61 from `1.375×` (0.56 at `1.125×`); 8192: 1.2–3.2; 16384: 2.3–5.3; below 256 limbs
classical division wins (0.29–0.93). -/
def useNewtonDivPre (m n : Nat) : Bool :=
  (256 ≤ n && 3 * n ≤ 2 * m) || (512 ≤ n && 5 * n ≤ 4 * m)

/-- Newton–Barrett division with the precomputed reciprocal (`divModNewton`'s body). -/
def DivPrecomputed.newtonRun (n kN : Nat) (V' : Thunk AzNat) (X : Thunk AzNat)
    (cache : Thunk BarrettCache) (U : AzNat) : AzNat × AzNat :=
  let U' := U <<< kN
  let j := (U'.limbs.size + n - 1) / n
  let qr := if newtonFFTThreshold ≤ n then newtonDivBlocksFFT cache.get V'.get n U' j 0 0
    else newtonDivBlocks shortProductBase V'.get X.get n U' j 0 0
  (qr.1, qr.2 >>> kN)

/-- The normalized dividend buffer: `U` with a zero limb on top, shifted left by `k`. -/
def DivPrecomputed.dividendBuf (U : AzNat) (k : Nat) (hk_le : k ≤ 63) : Array UInt64 :=
  let nU := U.limbs.size
  let UBufRaw : Array UInt64 := U.limbs ++ #[0]
  have h_UBufRaw_size : UBufRaw.size = nU + 1 := by
    show (U.limbs ++ #[0]).size = nU + 1
    rw [Array.size_append]; rfl
  if hk0 : k = 0 then UBufRaw
  else
    have hk_lb : 1 ≤ k := by omega
    (shiftLimbsLeft UBufRaw 0 (nU + 1) k (Nat.zero_le _)
      (by rw [h_UBufRaw_size]) hk_lb hk_le).1

theorem DivPrecomputed.dividendBuf_size (U : AzNat) (k : Nat) (hk_le : k ≤ 63) :
    (dividendBuf U k hk_le).size = U.limbs.size + 1 := by
  unfold dividendBuf
  dsimp only
  split_ifs
  · simp
  · rw [shiftLimbsLeft_size]; simp

/-- `U / V` and `U % V` from the data of `V`. -/
def DivPrecomputed.divMod (c : DivPrecomputed) (U : AzNat) : AzNat × AzNat :=
  match c with
  | .zero => (0, U)
  | .limb1 v d' inv k hk =>
    let qr := divModUInt64Pre U v d' inv k hk
    (qr.1, ofLimbs #[qr.2])
  | .limb2 V k hk d₁ d₀ rv =>
    if U.limbs.size < V.limbs.size then (0, U)
    else if U < V then (0, U)
    else
      let UBuf := dividendBuf U k hk
      let res := divModLimb2.go d₁ d₀ rv UBuf 0 (U.limbs.size + 1 - 0) 0 0
        (by rw [dividendBuf_size]; omega)
      (ofLimbs res.1, ofLimbs #[res.2.2, res.2.1] >>> k)
  | .multi V n k hk VBuf hsz hn hnorm kN V' X cache =>
    if hUV : U.limbs.size < n then (0, U)
    else if U < V then (0, U)
    else if useNewtonDivPre U.limbs.size n then newtonRun n kN V' X cache U
    else
      let nU := U.limbs.size
      have h_nU_ge_n : n ≤ nU := Nat.le_of_not_lt hUV
      let UBuf := dividendBuf U k hk
      have h_UBuf_size : UBuf.size = nU + 1 := dividendBuf_size U k hk
      let m := quotLimbCount UBuf nU n
      have h_n_pos : 0 < n := by omega
      have h_loA : 0 + n + m ≤ UBuf.size := by
        show 0 + n + quotLimbCount UBuf nU n ≤ UBuf.size
        have h_q := add_quotLimbCount_le UBuf h_nU_ge_n
        rw [h_UBuf_size]; omega
      have h_loB : 0 + n ≤ VBuf.size := by rw [hsz]; omega
      let res := recursiveDivModLimbsArr divDispatchThreshold UBuf VBuf 0 0 n m h_n_pos h_loA
        h_loB hnorm
      (ofLimbs (res.1.extract n (n + m) ++ #[res.2]), remInPlace res.1 n k hk)


/-- `U / V` from the data of `V`. -/
def DivPrecomputed.div (c : DivPrecomputed) (U : AzNat) : AzNat :=
  match c with
  | .zero => 0
  | .limb1 v d' inv k hk => (divModUInt64Pre U v d' inv k hk).1
  | .limb2 V k hk d₁ d₀ rv =>
    if U.limbs.size < V.limbs.size then 0
    else if U < V then 0
    else
      let UBuf := dividendBuf U k hk
      let res := divModLimb2.go d₁ d₀ rv UBuf 0 (U.limbs.size + 1 - 0) 0 0
        (by rw [dividendBuf_size]; omega)
      ofLimbs res.1
  | .multi V n k hk VBuf hsz hn hnorm kN V' X cache =>
    if hUV : U.limbs.size < n then 0
    else if U < V then 0
    else if useNewtonDivPre U.limbs.size n then (newtonRun n kN V' X cache U).1
    else
      let nU := U.limbs.size
      have h_nU_ge_n : n ≤ nU := Nat.le_of_not_lt hUV
      let UBuf := dividendBuf U k hk
      have h_UBuf_size : UBuf.size = nU + 1 := dividendBuf_size U k hk
      let m := quotLimbCount UBuf nU n
      have h_n_pos : 0 < n := by omega
      have h_loA : 0 + n + m ≤ UBuf.size := by
        show 0 + n + quotLimbCount UBuf nU n ≤ UBuf.size
        have h_q := add_quotLimbCount_le UBuf h_nU_ge_n
        rw [h_UBuf_size]; omega
      have h_loB : 0 + n ≤ VBuf.size := by rw [hsz]; omega
      let res := recursiveDivModLimbsArr divDispatchThreshold UBuf VBuf 0 0 n m h_n_pos h_loA
        h_loB hnorm
      ofLimbs (res.1.extract n (n + m) ++ #[res.2])

/-- `U % V` from the data of `V` (a one-limb divisor's remainder without writing the
quotient). -/
def DivPrecomputed.mod (c : DivPrecomputed) (U : AzNat) : AzNat :=
  match c with
  | .zero => U
  | .limb1 v d' inv k _ =>
    if h0 : U.limbs.size = 0 then ofLimbs #[0]
    else if h1 : U.limbs.size = 1 then
      ofLimbs #[(UInt64.divMod (U.limbs[0]'(by omega)) v).2]
    else ofLimbs #[modLimbPre U.limbs 0 U.limbs.size d' inv k (Nat.zero_le _) (Nat.le_refl _)]
  | .limb2 V k hk d₁ d₀ rv =>
    if U.limbs.size < V.limbs.size then U
    else if U < V then U
    else
      let UBuf := dividendBuf U k hk
      let res := divModLimb2.go d₁ d₀ rv UBuf 0 (U.limbs.size + 1 - 0) 0 0
        (by rw [dividendBuf_size]; omega)
      ofLimbs #[res.2.2, res.2.1] >>> k
  | .multi V n k hk VBuf hsz hn hnorm kN V' X cache =>
    if hUV : U.limbs.size < n then U
    else if U < V then U
    else if useNewtonDivPre U.limbs.size n then (newtonRun n kN V' X cache U).2
    else
      let nU := U.limbs.size
      have h_nU_ge_n : n ≤ nU := Nat.le_of_not_lt hUV
      let UBuf := dividendBuf U k hk
      have h_UBuf_size : UBuf.size = nU + 1 := dividendBuf_size U k hk
      let m := quotLimbCount UBuf nU n
      have h_n_pos : 0 < n := by omega
      have h_loA : 0 + n + m ≤ UBuf.size := by
        show 0 + n + quotLimbCount UBuf nU n ≤ UBuf.size
        have h_q := add_quotLimbCount_le UBuf h_nU_ge_n
        rw [h_UBuf_size]; omega
      have h_loB : 0 + n ≤ VBuf.size := by rw [hsz]; omega
      let res := recursiveDivModLimbsArr divDispatchThreshold UBuf VBuf 0 0 n m h_n_pos h_loA
        h_loB hnorm
      remInPlace res.1 n k hk

end Azurite.AzNat
