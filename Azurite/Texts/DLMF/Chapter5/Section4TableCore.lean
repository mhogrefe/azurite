/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section4Values
public import Azurite.Texts.DLMF.Chapter5.Section4Zeros
public import Azurite.Texts.DLMF.Chapter5.Section3
public import Azurite.AzBigExpFloat.Equiv.DigammaBracket
public import Azurite.AzBigExpFloat.Equiv.GammaBracket
public import Azurite.AzBigExpFloat.Equiv.LnGammaBracket
public import Azurite.AzBigExpFloat.Equiv.DirectedRounding
public import Azurite.AzBigExpFloat.Equiv.Conversion
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String

@[expose] public section

/-!
# DLMF Table 5.4.1: the certification machinery

For the zero `xₙ` of `ψ` in its unit interval (`(0, ∞)` for `n = 0`, `(−n, −n + 1)` for `n ≥ 1`)
take dyadic points `l = L/2^80 < r = (L + 2)/2^80` from a high-precision search.

* `ψ(l) < 0 < ψ(r)` (kernel-evaluated enclosures `digammaEncl`, `psiLowCheck`, `psiHighCheck`)
  and the monotonicity of `ψ` put `xₙ` in `(l, r)` (`zero_between`); the check also gives
  `ψ(l) > −10^{−18}`.
* `ln |Γ|` has derivative `ψ`, so by the mean value theorem
  `ψ(l)(xₙ − l) ≤ ln |Γ(xₙ)| − ln |Γ(l)| ≤ 0` (`log_abs_gamma_bracket`), hence
  `|Γ(l)|(1 + ψ(l)(xₙ − l)) ≤ |Γ(xₙ)| ≤ |Γ(l)|` (`abs_gamma_bracket`): one evaluation of `Γ` at the
  dyadic `l` (`gammaRowCore`, the reflection pipeline of `gammaExtremumCore` on exact inputs)
  pins `|Γ(xₙ)|` to within `|Γ(l)| · 10^{−18} · 2^{−79}`.
-/

open scoped Real
open Set

namespace Azurite.DLMF

open Azurite.AzBigExpFloat Encl

/-! ### Analysis -/

/-- `ln |Γ|` has derivative `ψ` off the poles. -/
theorem hasDerivAt_log_Gamma_real' {t : ℝ} (ht : ∀ m : ℕ, t ≠ -m) :
    HasDerivAt (fun t => Real.log (Real.Gamma t)) (psiR t) t := by
  have hp := ofReal_not_mem_gammaPoles ht
  have hG : Real.Gamma t ≠ 0 := Real.Gamma_ne_zero ht
  have h := (hasDerivAt_Gamma_real hp).log hG
  rw [mul_div_cancel_left₀ _ hG] at h
  exact h

/-- A zero of a monotone `ψ` lies between a point where `ψ < 0` and one where `ψ > 0`. -/
theorem zero_between {a b lv rv x : ℝ} (hmono : MonotoneOn psiR (Ioo a b)) (hl : lv ∈ Ioo a b)
    (hr : rv ∈ Ioo a b) (hx : x ∈ Ioo a b) (hψl : psiR lv < 0) (hψr : 0 < psiR rv)
    (hx0 : psiR x = 0) : lv < x ∧ x < rv := by
  constructor
  · by_contra h
    push Not at h
    have := hmono hx hl h
    linarith
  · by_contra h
    push Not at h
    have := hmono hr hx h
    linarith

/-- **Mean value theorem for `ln |Γ|`** between `l` and a zero `x > l` of `ψ`. -/
theorem log_abs_gamma_bracket {a b lv x : ℝ} (hmono : MonotoneOn psiR (Ioo a b))
    (hnp : ∀ t ∈ Ioo a b, ∀ m : ℕ, t ≠ -m) (hl : lv ∈ Ioo a b) (hx : x ∈ Ioo a b) (hlx : lv < x)
    (hx0 : psiR x = 0) :
    psiR lv * (x - lv) ≤ Real.log (Real.Gamma x) - Real.log (Real.Gamma lv) ∧
      Real.log (Real.Gamma x) - Real.log (Real.Gamma lv) ≤ 0 := by
  have hsub : Icc lv x ⊆ Ioo a b := fun t ht => ⟨by linarith [hl.1, ht.1], by linarith [hx.2, ht.2]⟩
  have hd : ∀ t ∈ Icc lv x, HasDerivAt (fun t => Real.log (Real.Gamma t)) (psiR t) t :=
    fun t ht => hasDerivAt_log_Gamma_real' (hnp t (hsub ht))
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (Real.Gamma t)) psiR hlx
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hξm : ξ ∈ Ioo a b := hsub (Ioo_subset_Icc_self hξ)
  have h1 : psiR lv ≤ psiR ξ := hmono hl hξm hξ.1.le
  have h2 : psiR ξ ≤ 0 := hx0 ▸ hmono hξm hx hξ.2.le
  have hpos : 0 < x - lv := by linarith
  have e : Real.log (Real.Gamma x) - Real.log (Real.Gamma lv) = psiR ξ * (x - lv) := by
    rw [hξe]; field_simp
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right h1 hpos.le, mul_nonpos_of_nonpos_of_nonneg h2 hpos.le⟩

/-- `|Γ(l)|(1 + ψ(l)(x − l)) ≤ |Γ(x)| ≤ |Γ(l)|` at a zero `x > l` of `ψ`. -/
theorem abs_gamma_bracket {a b lv x : ℝ} (hmono : MonotoneOn psiR (Ioo a b))
    (hnp : ∀ t ∈ Ioo a b, ∀ m : ℕ, t ≠ -m) (hl : lv ∈ Ioo a b) (hx : x ∈ Ioo a b) (hlx : lv < x)
    (hx0 : psiR x = 0) :
    |Real.Gamma lv| * (1 + psiR lv * (x - lv)) ≤ |Real.Gamma x| ∧
      |Real.Gamma x| ≤ |Real.Gamma lv| := by
  obtain ⟨h1, h2⟩ := log_abs_gamma_bracket hmono hnp hl hx hlx hx0
  have hGl := abs_pos.2 (Real.Gamma_ne_zero (hnp lv hl))
  have hGx := abs_pos.2 (Real.Gamma_ne_zero (hnp x hx))
  rw [← Real.log_abs, ← Real.log_abs (Real.Gamma lv)] at h1 h2
  have ex : |Real.Gamma x| = |Real.Gamma lv| *
      Real.exp (Real.log |Real.Gamma x| - Real.log |Real.Gamma lv|) := by
    rw [Real.exp_sub, Real.exp_log hGx, Real.exp_log hGl]; field_simp
  constructor
  · rw [ex]
    refine mul_le_mul_of_nonneg_left ?_ hGl.le
    calc 1 + psiR lv * (x - lv) ≤ Real.exp (psiR lv * (x - lv)) := by
          linarith [Real.add_one_le_exp (psiR lv * (x - lv))]
      _ ≤ _ := Real.exp_le_exp.2 h1
  · rw [ex]
    calc |Real.Gamma lv| * Real.exp (Real.log |Real.Gamma x| - Real.log |Real.Gamma lv|)
        ≤ |Real.Gamma lv| * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 h2) hGl.le
      _ = _ := mul_one _

/-! ### Dyadic literals and the kernel checks -/

/-- `m · 2^(−k)` as a float. -/
def dyadicF (m : ℤ) (k : ℕ) : AzBigExpFloat :=
  shiftLeft (ofAzInt (AzInt.ofInt m)) (AzInt.ofInt (-(k : ℤ)))

theorem toVal_dyadicF (m : ℤ) (k : ℕ) :
    (dyadicF m k).toVal = some (((m : ℝ) / 2 ^ k : ℝ) : EReal) := by
  have h := toVal_shiftLeft_of_toVal (toVal_ofAzInt (AzInt.ofInt m)) (AzInt.ofInt (-(k : ℤ)))
  rw [AzInt.toInt_ofInt, AzInt.toInt_ofInt] at h
  have e : dyadicF m k = ofAzInt (AzInt.ofInt m) <<< AzInt.ofInt (-(k : ℤ)) := rfl
  rw [e, h, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- `−10^{−18} < ψ(L/2^80) < 0`, checked on a 104-bit enclosure. -/
def psiLowCheck (pos : Bool) (L : ℤ) : Bool :=
  match digammaEncl (dyadicF L 80) (expOf (dyadicF L 80)) pos 104 with
  | some D => gtData (valData D.1) (-1) 18 && ltData (valData D.2) 0 0
  | none => false

/-- `ψ(R/2^80) > 0`, checked on a 104-bit enclosure. -/
def psiHighCheck (pos : Bool) (R : ℤ) : Bool :=
  match digammaEncl (dyadicF R 80) (expOf (dyadicF R 80)) pos 104 with
  | some D => gtData (valData D.1) 0 0
  | none => false

theorem psiCheck_encl {pos : Bool} {M : ℤ} {D : Encl}
    (hpos : pos = true → 0 < (M : ℝ) / 2 ^ 80)
    (hneg : pos = false → (M : ℝ) / 2 ^ 80 < 0 ∧ ∀ n : ℤ, (M : ℝ) / 2 ^ 80 ≠ n)
    (h : digammaEncl (dyadicF M 80) (expOf (dyadicF M 80)) pos 104 = some D) :
    IsEncl D (psiR ((M : ℝ) / 2 ^ 80)) :=
  digammaEncl_spec (toVal_dyadicF M 80) hpos hneg _ (by norm_num) h

theorem psiLowCheck_spec {pos : Bool} {L : ℤ} (h : psiLowCheck pos L = true)
    (hpos : pos = true → 0 < (L : ℝ) / 2 ^ 80)
    (hneg : pos = false → (L : ℝ) / 2 ^ 80 < 0 ∧ ∀ n : ℤ, (L : ℝ) / 2 ^ 80 ≠ n) :
    -(1 / 10 ^ 18 : ℝ) < psiR ((L : ℝ) / 2 ^ 80) ∧ psiR ((L : ℝ) / 2 ^ 80) < 0 := by
  unfold psiLowCheck at h
  split at h
  · rename_i D hD
    obtain ⟨l, u, hl, hu, h1, h2⟩ := psiCheck_encl hpos hneg hD
    rw [Bool.and_eq_true] at h
    have a := gtData_spec hl h.1
    have b := ltData_spec hu h.2
    push_cast at a b
    constructor <;> linarith
  · exact absurd h (by simp)

theorem psiHighCheck_spec {pos : Bool} {R : ℤ} (h : psiHighCheck pos R = true)
    (hpos : pos = true → 0 < (R : ℝ) / 2 ^ 80)
    (hneg : pos = false → (R : ℝ) / 2 ^ 80 < 0 ∧ ∀ n : ℤ, (R : ℝ) / 2 ^ 80 ≠ n) :
    0 < psiR ((R : ℝ) / 2 ^ 80) := by
  unfold psiHighCheck at h
  split at h
  · rename_i D hD
    obtain ⟨l, u, hl, hu, h1, h2⟩ := psiCheck_encl hpos hneg hD
    have a := gtData_spec hl h
    push_cast at a
    linarith
  · exact absurd h (by simp)

/-- `Γ(L/2^80)`: the pipeline of `gammaExtremumCore` on the exact inputs `l`, `1 − l`, `l + n`. -/
def gammaRowCore (n : ℕ) (L : ℤ) (w : ℕ) : Option (Bool × Encl) :=
  if n = 0 then
    (gammaExpEncl false (lnGammaBracketEncl (Encl.exact (dyadicF L 80)) (AzInt.ofInt 1)
      (w + gammaLnBits (AzInt.ofInt 1))) w).map fun b => (false, b)
  else
    let e' := AzInt.ofInt ((n.log2 + 2 : ℕ) : ℤ)
    let A := dyadicF (L + n * 2 ^ 80) 80
    gammaReflect false
      (gammaExpEncl false
        (lnGammaBracketEncl (Encl.exact (dyadicF (2 ^ 80 - L) 80)) e' (w + gammaLnBits e')) w)
      (if lt zero A then gammaSinOfFrac false (AzInt.ofInt (-(n : ℤ))) (Encl.exact A) (w + 16) w
        else none) w

/-- `a/10^24 < |Γ(L/2^80)| < c/10^24`, checked at 80 bits. -/
def gammaRowCheck (n : ℕ) (L a c : ℤ) : Bool :=
  match gammaRowCore n L 80 with
  | some (_, G) => enclIn G a c 24
  | none => false

theorem gammaRowCore_spec {n : ℕ} {L : ℤ} {w : ℕ} (hw : 64 ≤ w)
    (h0 : n = 0 → 0 < (L : ℝ) / 2 ^ 80)
    (h1 : n ≠ 0 → -(n : ℝ) < (L : ℝ) / 2 ^ 80 ∧ (L : ℝ) / 2 ^ 80 < -(n : ℝ) + 1)
    {neg : Bool} {G : Encl} (h : gammaRowCore n L w = some (neg, G)) :
    IsEnclPos G ((if neg then -1 else 1) * Real.Gamma ((L : ℝ) / 2 ^ 80)) := by
  unfold gammaRowCore at h
  set lv := (L : ℝ) / 2 ^ 80 with hlv
  by_cases hn : n = 0
  · rw [ite_eq_left_iff.mpr (fun h' => absurd hn h')] at h
    obtain ⟨b', hb', hbeq⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq] at hbeq
    obtain ⟨rfl, rfl⟩ := hbeq
    have hy := h0 hn
    have hL := lnGammaBracketEncl_spec (isEnclPos_exact (toVal_dyadicF L 80) hy) (AzInt.ofInt 1)
      (w := w + gammaLnBits (AzInt.ofInt 1)) (by omega)
    simpa [gammaVal] using gammaExpEncl_lnGamma (recip := false) hy hL hw hb'
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨hl1, hl2⟩ := h1 hn
    have hY : ((2 ^ 80 - L : ℤ) : ℝ) / 2 ^ 80 = -lv + 1 := by
      rw [hlv]; push_cast; field_simp; ring
    have hA : ((L + n * 2 ^ 80 : ℤ) : ℝ) / 2 ^ 80 = lv + n := by
      rw [hlv]; push_cast; field_simp; norm_num
    have := gammaReflect_spec (recip := false) (xv := lv) (by linarith) hw
      (fun G' hG => ?_) (fun neg' S' hS => ?_) h
    · simpa [gammaVal] using this
    · have hy : 0 < -lv + 1 := by linarith
      have hX := toVal_dyadicF (2 ^ 80 - L) 80
      rw [hY] at hX
      have hL := lnGammaBracketEncl_spec (isEnclPos_exact hX hy) (AzInt.ofInt ((n.log2 + 2 : ℕ) : ℤ))
        (w := w + gammaLnBits (AzInt.ofInt ((n.log2 + 2 : ℕ) : ℤ))) (by omega)
      simpa [gammaVal] using gammaExpEncl_lnGamma (recip := false) hy hL hw hG
    · split_ifs at hS with hc
      have hX := toVal_dyadicF (L + n * 2 ^ 80) 80
      rw [hA] at hX
      have hpos : 0 < lv + n := by linarith
      refine gammaSinOfFrac_spec (σ := false) (k := AzInt.ofInt (-(n : ℤ))) ?_
        (by omega : 64 ≤ w + 16) hw hS
      rw [AzInt.toInt_ofInt]
      convert isEnclPos_exact hX hpos using 1
      push_cast
      ring

theorem gammaRowCheck_spec {n : ℕ} {L a c : ℤ} (h : gammaRowCheck n L a c = true)
    (h0 : n = 0 → 0 < (L : ℝ) / 2 ^ 80)
    (h1 : n ≠ 0 → -(n : ℝ) < (L : ℝ) / 2 ^ 80 ∧ (L : ℝ) / 2 ^ 80 < -(n : ℝ) + 1) :
    (a : ℝ) / 10 ^ 24 < |Real.Gamma ((L : ℝ) / 2 ^ 80)| ∧
      |Real.Gamma ((L : ℝ) / 2 ^ 80)| < (c : ℝ) / 10 ^ 24 := by
  unfold gammaRowCheck at h
  split at h
  · rename_i neg G hG
    have hE := gammaRowCore_spec (by norm_num) h0 h1 hG
    have habs : (if neg then -1 else 1) * Real.Gamma ((L : ℝ) / 2 ^ 80) =
        |Real.Gamma ((L : ℝ) / 2 ^ 80)| := by
      obtain ⟨l, u, -, -, hl0, hl, -⟩ := hE
      have hp : 0 < (if neg then -1 else 1) * Real.Gamma ((L : ℝ) / 2 ^ 80) := by linarith
      rw [← abs_of_pos hp, abs_mul]
      split_ifs <;> simp
    rw [habs] at hE
    exact enclIn_spec hE.encloses0.encloses h
  · exact absurd h (by simp)

/-! ### The rows -/

/-- **A row `n ≥ 1` of Table 5.4.1** from the kernel checks. -/
theorem table_row {n : ℕ} (hn : 1 ≤ n) {L xa xc ga gc : ℤ}
    (hLlo : -(n : ℤ) * 2 ^ 80 < L) (hLhi : L + 2 < (-(n : ℤ) + 1) * 2 ^ 80)
    (hxa : xa * 2 ^ 80 < L * 10 ^ 21) (hxc : (L + 2) * 10 ^ 21 < xc * 2 ^ 80)
    (hgc : gc ≤ 10 ^ 22)
    (h1 : psiLowCheck false L = true) (h2 : psiHighCheck false (L + 2) = true)
    (h3 : gammaRowCheck n L (ga * 1000 + 1) (gc * 1000) = true) :
    (xa : ℝ) / 10 ^ 21 < psiZero n ∧ psiZero n < (xc : ℝ) / 10 ^ 21 ∧
      (ga : ℝ) / 10 ^ 21 < |Real.Gamma (psiZero n)| ∧
      |Real.Gamma (psiZero n)| < (gc : ℝ) / 10 ^ 21 := by
  set lv := (L : ℝ) / 2 ^ 80 with hlv
  set rv := ((L + 2 : ℤ) : ℝ) / 2 ^ 80 with hrv
  have h80 : (0 : ℝ) < 2 ^ 80 := by positivity
  have hlo : -(n : ℝ) < lv := by
    rw [hlv, lt_div_iff₀ h80]; exact_mod_cast hLlo
  have hhi : rv < -(n : ℝ) + 1 := by
    rw [hrv, div_lt_iff₀ h80]; exact_mod_cast hLhi
  have hlr : rv - lv = 2 / 2 ^ 80 := by rw [hlv, hrv]; push_cast; ring
  have hlI : lv ∈ Ioo (-(n : ℝ)) (-(n : ℝ) + 1) := ⟨hlo, by linarith⟩
  have hrI : rv ∈ Ioo (-(n : ℝ)) (-(n : ℝ) + 1) := ⟨by linarith, hhi⟩
  have hint : ∀ t ∈ Ioo (-(n : ℝ)) (-(n : ℝ) + 1), t < 0 ∧ ∀ m : ℤ, t ≠ m := fun t ht =>
    ⟨by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [ht.2], not_int_of_mem_Ioo ht⟩
  obtain ⟨hψl1, hψl2⟩ := psiLowCheck_spec h1 (fun h => absurd h (by simp))
    (fun _ => hint lv hlI)
  have hψr := psiHighCheck_spec h2 (fun h => absurd h (by simp))
    (fun _ => by rw [← hrv]; exact hint rv hrI)
  rw [← hrv] at hψr
  obtain ⟨hxI, hx0⟩ := psiZero_spec hn
  have hmono := (psiR_strictMonoOn hn).monotoneOn
  obtain ⟨hlx, hxr⟩ := zero_between hmono hlI hrI hxI hψl2 hψr hx0
  have hnp : ∀ t ∈ Ioo (-(n : ℝ)) (-(n : ℝ) + 1), ∀ m : ℕ, t ≠ -m := fun t ht =>
    not_neg_nat_of_mem_Ioo ht
  obtain ⟨hG1, hG2⟩ := abs_gamma_bracket hmono hnp hlI hxI hlx hx0
  obtain ⟨hg1, hg2⟩ := gammaRowCheck_spec h3 (fun h => absurd h (by omega)) (fun _ => ⟨hlo, by linarith⟩)
  rw [← hlv] at hg1 hg2 hψl1 hψl2
  have hga : ((ga * 1000 + 1 : ℤ) : ℝ) / 10 ^ 24 = (ga : ℝ) / 10 ^ 21 + 1 / 10 ^ 24 := by
    push_cast; ring
  have hgc2 : ((gc * 1000 : ℤ) : ℝ) / 10 ^ 24 = (gc : ℝ) / 10 ^ 21 := by
    push_cast; ring
  rw [hga] at hg1
  rw [hgc2] at hg2
  have hxa' : (xa : ℝ) / 10 ^ 21 < lv := by
    rw [hlv, div_lt_div_iff₀ (by positivity) h80]; exact_mod_cast hxa
  have hxc' : rv < (xc : ℝ) / 10 ^ 21 := by
    rw [hrv, div_lt_div_iff₀ h80 (by positivity)]; exact_mod_cast hxc
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  -- `|Γ(x)| ≥ |Γ(l)| − |Γ(l)| · 10^{−18} · 2/2^80 > ga/10^21 + 10^{−24} − 10^{−24}`
  have hgc' : (gc : ℝ) / 10 ^ 21 ≤ 10 := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by omega : gc ≤ 10 * 10 ^ 21)
  have hGl : |Real.Gamma lv| < 10 := by linarith
  have hd : 0 < psiZero n - lv := by linarith
  have hd2 : psiZero n - lv < 2 / 2 ^ 80 := by linarith
  have hprod : -(1 / 10 ^ 18 * (2 / 2 ^ 80)) < psiR lv * (psiZero n - lv) := by
    have : -(1 / 10 ^ 18 : ℝ) * (psiZero n - lv) < psiR lv * (psiZero n - lv) :=
      mul_lt_mul_of_pos_right hψl1 hd
    nlinarith
  have hsmall : (10 : ℝ) * (1 / 10 ^ 18 * (2 / 2 ^ 80)) < 1 / 10 ^ 24 := by norm_num
  have habs0 : 0 ≤ |Real.Gamma lv| := abs_nonneg _
  nlinarith

/-- **Row `n = 0` of Table 5.4.1** (the minimum of `Γ` on `(0, ∞)`) from the kernel checks. -/
theorem table_row_zero {L xa xc ga gc : ℤ} (hL0 : 0 < L)
    (hxa : xa * 2 ^ 80 < L * 10 ^ 21) (hxc : (L + 2) * 10 ^ 21 < xc * 2 ^ 80)
    (hgc : gc ≤ 10 ^ 22)
    (h1 : psiLowCheck true L = true) (h2 : psiHighCheck true (L + 2) = true)
    (h3 : gammaRowCheck 0 L (ga * 1000 + 1) (gc * 1000) = true) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hmin : IsMinOn Real.Gamma (Ioi 0) x₀) :
    (xa : ℝ) / 10 ^ 21 < x₀ ∧ x₀ < (xc : ℝ) / 10 ^ 21 ∧
      (ga : ℝ) / 10 ^ 21 < Real.Gamma x₀ ∧ Real.Gamma x₀ < (gc : ℝ) / 10 ^ 21 := by
  set lv := (L : ℝ) / 2 ^ 80 with hlv
  set rv := ((L + 2 : ℤ) : ℝ) / 2 ^ 80 with hrv
  have h80 : (0 : ℝ) < 2 ^ 80 := by positivity
  have hlo : 0 < lv := by rw [hlv]; exact div_pos (by exact_mod_cast hL0) h80
  have hlr : rv - lv = 2 / 2 ^ 80 := by rw [hlv, hrv]; push_cast; ring
  set b := max x₀ rv + 1
  have hlI : lv ∈ Ioo (0 : ℝ) b := ⟨hlo, by simp only [b]; linarith [le_max_right x₀ rv]⟩
  have hrI : rv ∈ Ioo (0 : ℝ) b := ⟨by linarith, by simp only [b]; linarith [le_max_right x₀ rv]⟩
  have hxI : x₀ ∈ Ioo (0 : ℝ) b := ⟨hx₀, by simp only [b]; linarith [le_max_left x₀ rv]⟩
  obtain ⟨hψl1, hψl2⟩ := psiLowCheck_spec h1 (fun _ => hlo) (fun h => absurd h (by simp))
  have hψr := psiHighCheck_spec h2 (fun _ => by rw [← hrv]; linarith)
    (fun h => absurd h (by simp))
  rw [← hrv] at hψr
  have hx0 : psiR x₀ = 0 := by
    rw [psiR, dlmf_5_3_F3_zero hx₀ hmin, Complex.zero_re]
  have hmono : MonotoneOn psiR (Ioo (0 : ℝ) b) := psiR_mono.mono fun t ht => mem_Ioi.mpr ht.1
  obtain ⟨hlx, hxr⟩ := zero_between hmono hlI hrI hxI hψl2 hψr hx0
  have hnp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ m : ℕ, t ≠ -m := fun t ht m h => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [ht.1]
  obtain ⟨hG1, hG2⟩ := abs_gamma_bracket hmono hnp hlI hxI hlx hx0
  obtain ⟨hg1, hg2⟩ := gammaRowCheck_spec h3 (fun _ => hlo) (fun h => absurd rfl h)
  rw [← hlv] at hg1 hg2 hψl1 hψl2
  have hga : ((ga * 1000 + 1 : ℤ) : ℝ) / 10 ^ 24 = (ga : ℝ) / 10 ^ 21 + 1 / 10 ^ 24 := by
    push_cast; ring
  have hgc2 : ((gc * 1000 : ℤ) : ℝ) / 10 ^ 24 = (gc : ℝ) / 10 ^ 21 := by
    push_cast; ring
  rw [hga] at hg1
  rw [hgc2] at hg2
  rw [abs_of_pos (Real.Gamma_pos_of_pos hx₀)] at hG1 hG2
  have hxa' : (xa : ℝ) / 10 ^ 21 < lv := by
    rw [hlv, div_lt_div_iff₀ (by positivity) h80]; exact_mod_cast hxa
  have hxc' : rv < (xc : ℝ) / 10 ^ 21 := by
    rw [hrv, div_lt_div_iff₀ h80 (by positivity)]; exact_mod_cast hxc
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  have hgc' : (gc : ℝ) / 10 ^ 21 ≤ 10 := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by omega : gc ≤ 10 * 10 ^ 21)
  have hGl : |Real.Gamma lv| < 10 := by linarith
  have hd : 0 < x₀ - lv := by linarith
  have hd2 : x₀ - lv < 2 / 2 ^ 80 := by linarith
  have hprod : -(1 / 10 ^ 18 * (2 / 2 ^ 80)) < psiR lv * (x₀ - lv) := by
    have : -(1 / 10 ^ 18 : ℝ) * (x₀ - lv) < psiR lv * (x₀ - lv) :=
      mul_lt_mul_of_pos_right hψl1 hd
    nlinarith
  have hsmall : (10 : ℝ) * (1 / 10 ^ 18 * (2 / 2 ^ 80)) < 1 / 10 ^ 24 := by norm_num
  have habs0 : 0 ≤ |Real.Gamma lv| := abs_nonneg _
  nlinarith

end Azurite.DLMF
