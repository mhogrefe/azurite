/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaConv

@[expose] public section

/-!
# The enclosure of the reciprocal of the complex gamma function

`crgamBoxE` encloses `1/Γ(a + ib)`, `b > 0`, from the two enclosures of `cgamCore` (`GammaBracket.lean`): `E` of `Γ(x + ib) P` and `P`
of the rising product `∏_{j<δ} (x + ib + j)`.

* Without the reflection, `x = a ≥ 1/2`: `1/Γ(a + ib) = P/E`.
* With the reflection, `x = 1 − a`: `1/Γ(a + ib) = sin (π(a + ib)) conj E / (π conj P)`.

The quotient of `Γ` is turned over, so no reciprocal of an enclosure of `Γ` is formed, and the relative errors of the parts are those of
`cgamBoxE`.

* `crgamBoxE_spec_direct`, `crgamBoxE_spec_refl`: the enclosure is sound;
* `CoreFam.rbox_direct`, `CoreFam.rbox_refl`: its widths tend to `0` for a family of enclosures of the argument;
* `crgamBox`, `crgamBox_spec`, `crgamBox_conv`: the enclosure for floats, sound, with widths that tend to `0`.
-/

namespace Azurite.AzBigExpFloat

open Finset Filter Topology
open Complex (I)

/-- **The enclosure of `1/Γ(a + ib)`** from enclosures, with the arguments of `cgamBoxE`. -/
def crgamBoxE (V w : ℕ) (refl : Bool) (X B : Encl) (neg odd : Bool) (A A' : Encl) : Option CEncl :=
  if lt zero B.1 then
    if refl then
      match cgamCore V w X B, cgamSinPi V neg odd A A' B with
      | some (E, P), some s =>
        if lt zero (cNorm V (cMul V (Encl.pi V, ptEncl zero) (conjC P))).1 then
          some (cDiv V (cMul V s (conjC E)) (cMul V (Encl.pi V, ptEncl zero) (conjC P)))
        else none
      | _, _ => none
    else
      match cgamCore V w X B with
      | some (E, P) => if lt zero (cNorm V E).1 then some (cDiv V P E) else none
      | none => none
  else none

theorem gamma_mk_ne_zero (x : ℝ) {b : ℝ} (hb : b ≠ 0) : Complex.Gamma ⟨x, b⟩ ≠ 0 :=
  Complex.Gamma_ne_zero fun m h => by
    have := congrArg Complex.im h
    simp at this
    exact hb this

/-- `crgamBoxE` without the reflection encloses `1/Γ`. -/
theorem crgamBoxE_spec_direct {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {neg odd : Bool} {A A' : Encl} {av bv : ℝ} (hX : IsEncl X av)
    (hB : IsEncl B bv) {q : CEncl} (h : crgamBoxE V w false X B neg odd A A' = some q) : IsC q (Complex.Gamma ⟨av, bv⟩)⁻¹ := by
  have hV0 : V ≠ 0 := by omega
  unfold crgamBoxE at h
  by_cases hb : lt zero B.1 = true
  swap
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp)
  rw [ite_eq_left hb, ite_eq_right (by simp)] at h
  have hb0 : 0 < bv := pos_of_isEnclPos (isEnclPos_of_lt' hB hb)
  split at h
  · next E P hEP =>
    split_ifs at h with hpos
    obtain rfl := Option.some.inj h
    obtain ⟨-, δ, hP, hE⟩ := cgamCore_spec hV hX hB hb0 hEP
    have hP0 := prod_add_ne_zero (x := av) hb0.ne' δ
    have := cDiv_isC hV0 hP hE hpos
    rwa [div_mul_cancel_right₀ hP0] at this
  · exact absurd h (by simp)

/-- The reflection formula for the reciprocal. -/
theorem recip_gamma_reflect {a b : ℝ} (hb : b ≠ 0) (P : ℂ) (hP : P ≠ 0) :
    (Complex.Gamma ⟨a, b⟩)⁻¹ = Complex.sin (Real.pi * (⟨a, b⟩ : ℂ)) * (starRingEnd ℂ) (Complex.Gamma ⟨1 - a, b⟩ * P)
      / ((Real.pi : ℂ) * (starRingEnd ℂ) P) := by
  set z : ℂ := ⟨a, b⟩ with hz
  set u : ℂ := ⟨1 - a, b⟩ with hu
  have h1z : 1 - z = (starRingEnd ℂ) u := by apply Complex.ext <;> simp [hz, hu]
  have hrefl := CGamma.gamma_reflect (z := z) (by simp [hz, hb])
  rw [h1z, Complex.Gamma_conj] at hrefl
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : Complex.Gamma z ≠ 0 := gamma_mk_ne_zero a hb
  have hcP : (starRingEnd ℂ) P ≠ 0 := (map_ne_zero _).mpr hP
  rw [eq_div_iff (mul_ne_zero hπ0 hcP), map_mul, inv_mul_eq_iff_eq_mul₀ hG]
  linear_combination (-(starRingEnd ℂ) P) * hrefl

/-- `crgamBoxE` with the reflection encloses `1/Γ`. -/
theorem crgamBoxE_spec_refl {V w : ℕ} (hV : 64 ≤ V) {X B : Encl} {neg odd : Bool} {A A' : Encl} {av bv d : ℝ} {k : ℤ}
    (hX : IsEncl X (1 - av)) (hB : IsEncl B bv) (hav : av = k + d) (hneg : if neg then d ≤ 0 else 0 ≤ d) (hodd : odd = true ↔ Odd k)
    (hA : IsEncl A |d|) (hA' : IsEncl A' (1 / 2 - |d|)) {q : CEncl} (h : crgamBoxE V w true X B neg odd A A' = some q) :
    IsC q (Complex.Gamma ⟨av, bv⟩)⁻¹ := by
  have hV0 : V ≠ 0 := by omega
  unfold crgamBoxE at h
  by_cases hb : lt zero B.1 = true
  swap
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp)
  rw [ite_eq_left hb, ite_eq_left rfl] at h
  have hBp := isEnclPos_of_lt' hB hb
  have hb0 : 0 < bv := pos_of_isEnclPos hBp
  split at h
  · next E P s hEP hs =>
    split_ifs at h with hpos
    obtain rfl := Option.some.inj h
    obtain ⟨-, δ, hP, hE⟩ := cgamCore_spec hV hX hB hb0 hEP
    have hS := cgamSinPi_spec hV hav hneg hodd hA hA' hBp hs
    have hnum := cMul_isC hV0 hS (conjC_isC hE)
    have hden := cMul_isC hV0 (p := (Encl.pi V, ptEncl zero)) (z := (Real.pi : ℂ))
      ⟨by simpa using (enclosesPos_pi hV).encloses0.encloses, by simpa using ptEncl_spec toVal_zero_real⟩ (conjC_isC hP)
    rw [recip_gamma_reflect hb0.ne' _ (prod_add_ne_zero (x := 1 - av) hb0.ne' δ)]
    exact cDiv_isC hV0 hnum hden hpos
  · exact absurd h (by simp)

/-! ### The widths -/

section Fam

variable {V : ℕ → ℕ} {X B : ℕ → Encl} {x b : ℝ}

/-- **Without the reflection the enclosure of `1/Γ(x + ib)` converges.** -/
theorem CoreFam.rbox_direct (F : CoreFam V X B x b) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, ∀ (neg odd : Bool) (A A' : Encl),
      crgamBoxE (V w) w false (X w) (B w) neg odd A A' = some (Q w) ∧ CW (Q w) (Complex.Gamma ⟨x, b⟩)⁻¹ (ε w) := by
  obtain ⟨E, r, tr, hr0, hcore⟩ := F.core
  have gu := GS.half_pow F.hV
  refine ⟨fun w => cDiv (V w) (cgamRising (V w) (X w) (B w) (famShift V X B w)) (E w),
    fun w => (6 * r w + 76 * r w + 404 * (1 / 2 : ℝ) ^ V w) * ‖(Complex.Gamma ⟨x, b⟩)⁻¹‖, ?_, ?_⟩
  · have := (((tr.const_mul 6).add (tr.const_mul 76)).add (gu.const_mul 404).tendsto).mul_const ‖(Complex.Gamma ⟨x, b⟩)⁻¹‖
    simpa using this
  filter_upwards [hcore, F.lt_zero_B, tr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))] with w hc hB h64 neg odd A A'
  obtain ⟨c1, c2, c3⟩ := hc
  have hV64 : 64 ≤ V w := by have := F.hV w; omega
  have hP0 := prod_add_ne_zero (x := x) F.hb.ne' (famShift V X B w)
  have hG0 := gamma_mk_ne_zero x F.hb.ne'
  obtain ⟨d1, d2⟩ := RC.div (by omega : V w ≠ 0) (by linarith [half_pow_le_4096 hV64]) c3 c2 (mul_ne_zero hG0 hP0) (hr0 w)
    (by linarith) (hr0 w) h64
  rw [div_mul_cancel_right₀ hP0] at d2
  refine ⟨?_, d2⟩
  unfold crgamBoxE
  rw [ite_eq_left hB, ite_eq_right (by simp), c1]
  dsimp only
  rw [ite_eq_left d1]

/-- **With the reflection the enclosure of `1/Γ(a + ib)` converges**: `X w` encloses `1 − a`, and `a = k + d` with `|d| ≤ 1/2`. -/
theorem CoreFam.rbox_refl {a : ℝ} (F : CoreFam V X B (1 - a) b) {A A' : ℕ → Encl} {d : ℝ} {k : ℤ} {neg odd : Bool} (hav : a = k + d)
    (hd : |d| ≤ 1 / 2) (hneg : if neg then d ≤ 0 else 0 ≤ d) (hodd : odd = true ↔ Odd k)
    (hA : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A w) |d| (ε w))
    (hA' : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A' w) (1 / 2 - |d|) (ε w)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      crgamBoxE (V w) w true (X w) (B w) neg odd (A w) (A' w) = some (Q w) ∧ CW (Q w) (Complex.Gamma ⟨a, b⟩)⁻¹ (ε w) := by
  have hV := F.hV
  have hb := F.hb
  obtain ⟨E, r, tr, hr0, hcore⟩ := F.core
  obtain ⟨s, εs, gs, hsin⟩ := F.sin hd hA hA' neg odd
  obtain ⟨εA, -, eA⟩ := hA
  obtain ⟨εA', -, eA'⟩ := hA'
  obtain ⟨lB, -, eB⟩ := F.awB.toLW_of_pos hb (Eventually.of_forall fun _ => le_rfl)
  set z : ℂ := ⟨a, b⟩ with hz
  set u' : ℂ := ⟨1 - a, b⟩ with hu'
  have h1z : 1 - z = (starRingEnd ℂ) u' := by apply Complex.ext <;> simp [hz, hu']
  have hrefl := CGamma.gamma_reflect (z := z) (by simp [hz, hb.ne'])
  have hπ0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hSz : Complex.sin (Real.pi * z) ≠ 0 := fun h => hπ0 (by rw [← hrefl, h, zero_mul, mul_zero])
  have hn : 0 < ‖Complex.sin (Real.pi * z)‖ := norm_pos_iff.mpr hSz
  have gu := GS.half_pow hV
  have tu := gu.tendsto
  have trs : Tendsto (fun w => εs w / ‖Complex.sin (Real.pi * z)‖) atTop (𝓝 0) := by
    simpa using gs.tendsto.div_const ‖Complex.sin (Real.pi * z)‖
  have tden : Tendsto (fun w => 2 * (6 * (1 / 2 : ℝ) ^ V w) + 2 * r w + 4 * (6 * (1 / 2 : ℝ) ^ V w) * r w + 128 * (1 / 2 : ℝ) ^ V w)
      atTop (𝓝 0) :=
    tendsto_zero_congr (((((tu.const_mul 6).const_mul 2).add (tr.const_mul 2)).add (((tu.const_mul 6).const_mul 4).mul tr)).add
      (tu.const_mul 128)) (by norm_num) fun w => rfl
  have tnum : Tendsto (fun w => 2 * (εs w / ‖Complex.sin (Real.pi * z)‖) + 2 * r w + 4 * (εs w / ‖Complex.sin (Real.pi * z)‖) * r w
      + 128 * (1 / 2 : ℝ) ^ V w) atTop (𝓝 0) :=
    tendsto_zero_congr ((((trs.const_mul 2).add (tr.const_mul 2)).add ((trs.const_mul 4).mul tr)).add (tu.const_mul 128))
      (by norm_num) fun w => rfl
  refine ⟨fun w => cDiv (V w) (cMul (V w) (s w) (conjC (E w)))
      (cMul (V w) (Encl.pi (V w), ptEncl zero) (conjC (cgamRising (V w) (X w) (B w) (famShift V X B w)))),
    fun w => (6 * (2 * (εs w / ‖Complex.sin (Real.pi * z)‖) + 2 * r w + 4 * (εs w / ‖Complex.sin (Real.pi * z)‖) * r w
        + 128 * (1 / 2 : ℝ) ^ V w)
      + 76 * (2 * (6 * (1 / 2 : ℝ) ^ V w) + 2 * r w + 4 * (6 * (1 / 2 : ℝ) ^ V w) * r w + 128 * (1 / 2 : ℝ) ^ V w)
      + 404 * (1 / 2 : ℝ) ^ V w) * ‖(Complex.Gamma z)⁻¹‖, ?_, ?_⟩
  · exact tendsto_zero_congr ((((tnum.const_mul 6).add (tden.const_mul 76)).add (tu.const_mul 404)).mul_const ‖(Complex.Gamma z)⁻¹‖)
      (by norm_num) fun w => rfl
  filter_upwards [hcore, hsin, eA, eA', eB, F.lt_zero_B, tr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    trs.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)), tnum.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    tden.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))] with w hc hs kA kA' kB hB r1 rs1 rn1 rd64
  obtain ⟨c1, c2, c3⟩ := hc
  obtain ⟨t, hs, hw⟩ := hs
  have hV64 : 64 ≤ V w := by have := hV w; omega
  have hV0 : V w ≠ 0 := by omega
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V w := by positivity
  have hu1 := half_pow_le_4096 hV64
  have hSs := cgamSinPi_spec hV64 hav hneg hodd kA.toA.isEncl kA'.toA.isEncl kB.2.isEnclPos hs
  have hεs0 := hw.nonneg
  have hsRC : RC (s w) (Complex.sin (Real.pi * z)) (εs w / ‖Complex.sin (Real.pi * z)‖) :=
    (hw.retarget hSs).mono (by rw [div_mul_cancel₀ _ hn.ne'])
  have hπ : RC (Encl.pi (V w), ptEncl zero) (Real.pi : ℂ) (6 * (1 / 2 : ℝ) ^ V w) := by
    have hnπ : ‖(Real.pi : ℂ)‖ = Real.pi := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    unfold RC
    rw [hnπ]
    constructor
    · have := ((LEncl.pi hV64).toA (by positivity) (by linarith)).toA
      rw [Complex.ofReal_re]
      exact this.mono (by nlinarith [Real.pi_pos])
    · rw [Complex.ofReal_im]
      exact ⟨0, 0, toVal_zero_real, toVal_zero_real, le_rfl, le_rfl, by rw [sub_self]; exact mul_nonneg (by positivity) Real.pi_pos.le⟩
  have den := RC.mul hV0 (by linarith) hπ c3.conj (by positivity) (by linarith) (hr0 w) r1
  have num := RC.mul hV0 (by linarith) hsRC c2.conj (by positivity) rs1 (hr0 w) r1
  have hP0 := prod_add_ne_zero (x := 1 - a) hb.ne' (famShift V X B w)
  have hden0 : (Real.pi : ℂ) * (starRingEnd ℂ) (∏ j ∈ range (famShift V X B w), (u' + j)) ≠ 0 :=
    mul_ne_zero hπ0 ((map_ne_zero _).mpr hP0)
  have hrs0 : 0 ≤ εs w / ‖Complex.sin (Real.pi * z)‖ := div_nonneg hεs0 hn.le
  obtain ⟨d1, d2⟩ := RC.div hV0 (by linarith) num den hden0 (by nlinarith [hr0 w, mul_nonneg hrs0 (hr0 w)]) rn1
    (by nlinarith [hr0 w, mul_nonneg hu0 (hr0 w)]) rd64
  rw [← recip_gamma_reflect hb.ne' _ hP0] at d2
  refine ⟨?_, d2⟩
  unfold crgamBoxE
  rw [ite_eq_left hB, ite_eq_left rfl, c1, hs]
  dsimp only
  rw [ite_eq_left d1]

end Fam

/-! ### Floats -/

/-- **The enclosure of `1/Γ(a + ib)`** for finite floats `a` and `b > 0` at the working precision `w`; `none` if a test fails. -/
def crgamBox (a b : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  if le halfF a then
    crgamBoxE (cgamPrec a b w) w false (ptEncl a) (ptEncl b) false false (ptEncl zero) (ptEncl zero)
  else
    crgamBoxE (cgamPrec a b w) w true (sumEncl [one, -a] (cgamPrec a b w)) (ptEncl b) (sumIsNeg [a, -(ofAzInt (cgamNearInt a))])
      (cgamNearInt a).isOdd (sumEncl (cgamAbsD a) (cgamPrec a b w)) (sumEncl (halfF :: negL (cgamAbsD a)) (cgamPrec a b w))

/-- **`crgamBox` encloses `1/Γ(a + ib)`.** -/
theorem crgamBox_spec {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    {w : ℕ} {q : CEncl} (h : crgamBox a b w = some q) : IsC q (Complex.Gamma ⟨av, bv⟩)⁻¹ := by
  have hV : 64 ≤ cgamPrec a b w := by have := le_cgamPrec a b w; omega
  have hV0 : cgamPrec a b w ≠ 0 := by omega
  unfold crgamBox at h
  by_cases hhalf : le halfF a = true
  · rw [ite_eq_left hhalf] at h
    exact crgamBoxE_spec_direct hV (ptEncl_spec ha) (ptEncl_spec hb) h
  · rw [ite_eq_right hhalf] at h
    obtain ⟨hD, hneg⟩ := cgamAbsD_spec ha
    have hX : ListV [one, -a] (1 - av) := (ListV.cons toVal_one' (ListV.single (toVal_neg_of_coe ha))).congr (by ring)
    have hA' : ListV (halfF :: negL (cgamAbsD a)) (1 / 2 - |av - (cgamNearInt a).toInt|) :=
      (ListV.cons toVal_halfF hD.neg).congr (by ring)
    exact crgamBoxE_spec_refl hV (hX.isEncl hV0) (ptEncl_spec hb) (k := (cgamNearInt a).toInt)
      (d := av - (cgamNearInt a).toInt) (by ring) hneg (AzInt.isOdd_iff _) (hD.isEncl hV0) (hA'.isEncl hV0) h

/-- **The enclosure of `1/Γ(a + ib)` for floats converges**: from some working precision on it is found, and its widths tend to `0`. -/
theorem crgamBox_conv {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      crgamBox a b w = some (Q w) ∧ CW (Q w) (Complex.Gamma ⟨av, bv⟩)⁻¹ (ε w) := by
  have hBf : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atTop, AEncl (ptEncl b) bv (C * (1 / 2 : ℝ) ^ cgamPrec a b w) :=
    ⟨0, le_rfl, Eventually.of_forall fun w => ⟨bv, bv, hb, hb, le_rfl, le_rfl, by simp⟩⟩
  by_cases hhalf : le halfF a = true
  · have hx : 1 / 2 ≤ av := (le_eq_true_iff toVal_halfF ha).mp hhalf
    have F : CoreFam (cgamPrec a b) (fun _ => ptEncl a) (fun _ => ptEncl b) av bv :=
      { hV := le_cgamPrec a b, hVpb := pb_cgamPrecOf _, hx := by linarith, hb := hb0
        hX := ⟨0, le_rfl, Eventually.of_forall fun w => ⟨av, av, ha, ha, le_rfl, le_rfl, by simp⟩⟩, hB := hBf }
    obtain ⟨Q, ε, tε, h⟩ := F.rbox_direct
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold crgamBox
    rw [ite_eq_left hhalf]
    exact hw _ _ _ _
  · have hx : av < 1 / 2 := not_le.mp fun h => hhalf ((le_eq_true_iff toVal_halfF ha).mpr h)
    have hV0 : ∀ w, cgamPrec a b w ≠ 0 := fun w => by have := le_cgamPrec a b w; omega
    have hXl : ListV [one, -a] (1 - av) := (ListV.cons toVal_one' (ListV.single (toVal_neg_of_coe ha))).congr (by ring)
    have F : CoreFam (cgamPrec a b) (fun w => sumEncl [one, -a] (cgamPrec a b w)) (fun _ => ptEncl b) (1 - av) bv :=
      { hV := le_cgamPrec a b, hVpb := pb_cgamPrecOf _, hx := by linarith, hb := hb0
        hX := ⟨4 * |1 - av|, by positivity, Eventually.of_forall fun w => (sumEncl_aencl hXl (hV0 w)).1⟩, hB := hBf }
    obtain ⟨hD, hneg⟩ := cgamAbsD_spec ha
    have hd := cgamNearInt_spec ha
    have hA'l : ListV (halfF :: negL (cgamAbsD a)) (1 / 2 - |av - (cgamNearInt a).toInt|) :=
      (ListV.cons toVal_halfF hD.neg).congr (by ring)
    have gu := GS.half_pow (le_cgamPrec a b)
    obtain ⟨Q, ε, tε, h⟩ := F.rbox_refl (k := (cgamNearInt a).toInt) (d := av - (cgamNearInt a).toInt)
      (neg := sumIsNeg [a, -(ofAzInt (cgamNearInt a))]) (odd := (cgamNearInt a).isOdd)
      (A := fun w => sumEncl (cgamAbsD a) (cgamPrec a b w)) (A' := fun w => sumEncl (halfF :: negL (cgamAbsD a)) (cgamPrec a b w))
      (by ring) hd hneg (AzInt.isOdd_iff _)
      ⟨_, gu.const_mul _, Eventually.of_forall fun w =>
        (sumEncl_aencl hD (hV0 w)).2 (abs_nonneg _)⟩
      ⟨_, gu.const_mul _, Eventually.of_forall fun w =>
        (sumEncl_aencl hA'l (hV0 w)).2 (by linarith)⟩
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold crgamBox
    rw [ite_eq_right hhalf]
    exact hw

end Azurite.AzBigExpFloat
