/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.DigammaWidth

@[expose] public section

/-!
# The enclosure of the complex digamma function converges

For a family of enclosures `X w`, `B w` of fixed numbers with widths that are multiples of `2^(−V w)` (`CoreFam` of `GammaConv.lean`):

* `CoreFam.psiMain`: `Log y − 1/(2y)` at `y = x + δ + ib` has an enclosure with a geometrically small width;
* `cpsiHarm_at`: the sum `∑_{j<δ} 1/(u + j)` at one working precision;
* `CoreFam.psiDirect`: from some `w` on the tests of `cpsiDirect` succeed and its widths tend to `0`; the series is that of
  `MuHyp.psiNu_width` under the hypotheses that `CoreFam.pre` gives;
* `CoreFam.psiBox_refl`: the same with the reflection formula;
* `cpsiBox_conv`: for floats.
-/

namespace Azurite.AzBigExpFloat

open Finset Filter Topology
open Complex (I)

/-! ### A quotient by a family that is bounded below -/

/-- The quotient by a family of enclosures of numbers that are at least `m > 0`. -/
theorem AW.divPosOf {a b : ℕ → Encl} {x y : ℕ → ℝ} {V : ℕ → ℕ} (hV : ∀ w, w + 64 ≤ V w) (ha : AW a x) (hb : AW b y) {m : ℝ}
    (hm : 0 < m) (h1 : ∀ᶠ w in atTop, m ≤ y w) (hpb : PB fun w => x w / y w) :
    AW (fun w => Encl.divPos (V w) (a w) (b w)) fun w => x w / y w := by
  obtain ⟨hx, ε₁, g1, e1⟩ := ha
  obtain ⟨hy, ε₂, g2, e2⟩ := hb
  refine ⟨hpb, fun w => ε₁ w / (m / 2) + (|x w| + 1) * ε₂ w / (m / 2) ^ 2 + 4 * ((|x w| + 1) / (m / 2)) * (1 / 2 : ℝ) ^ V w, ?_, ?_⟩
  · have := ((g1.const_mul (2 / m)).add ((GS.pb_mul (hx.abs.add (PB.const 1)) g2).const_mul (4 / m ^ 2))).add
      (GS.pb_mul ((hx.abs.add (PB.const 1)).const_mul (8 / m)) (GS.half_pow hV))
    refine this.of_le (Eventually.of_forall fun w => le_of_eq ?_)
    congr 1
    field_simp
    ring
  · filter_upwards [e1, e2, g1.eventually_le one_pos, g2.eventually_le (half_pos hm), h1] with w k1 k2 k3 k4 k5
    have : NeZero (V w) := ⟨by have := hV w; omega⟩
    exact AEncl.divPos k1 k2 (half_pos hm) (by linarith [le_abs_self (ε₂ w)]) (by linarith [le_abs_self (ε₁ w)])

/-! ### The sum of the shift -/

theorem norm_sum_inv_le {x bv : ℝ} (hx : 0 < x) (k : ℕ) : ‖∑ j ∈ range k, 1 / ((⟨x, bv⟩ : ℂ) + j)‖ ≤ k / x := by
  calc ‖∑ j ∈ range k, 1 / ((⟨x, bv⟩ : ℂ) + j)‖ ≤ ∑ j ∈ range k, ‖1 / ((⟨x, bv⟩ : ℂ) + j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range k, 1 / x := sum_le_sum fun j _ => by
        rw [norm_div, norm_one]
        have hre : x ≤ ‖(⟨x, bv⟩ : ℂ) + j‖ := by
          have h := Complex.re_le_norm ((⟨x, bv⟩ : ℂ) + j)
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          simp only [Complex.add_re, Complex.natCast_re] at h
          linarith
        exact one_div_le_one_div_of_le hx hre
    _ = k / x := by rw [sum_const, card_range, nsmul_eq_mul, mul_one_div]

/-- **The sum of the shift at one working precision**: the tests succeed, and the width is the number of terms times that of one. -/
theorem cpsiHarm_at {V : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv r : ℝ} (hx : 0 < x) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 64)
    (hf : ∀ j : ℕ, RC (cgamY V X B j) ((⟨x, bv⟩ : ℂ) + j) r) (N : ℕ)
    (hsmall : (N : ℝ) * ((38 * r + 138 * (1 / 2 : ℝ) ^ V) / x + 4 * ((N : ℝ) / x + 2) * (1 / 2 : ℝ) ^ V) ≤ 1) :
    ∀ δ : ℕ, δ ≤ N → ∃ H : CEncl, cpsiHarm V X B δ = some H ∧
      CW H (∑ j ∈ range δ, 1 / ((⟨x, bv⟩ : ℂ) + j))
        ((δ : ℝ) * ((38 * r + 138 * (1 / 2 : ℝ) ^ V) / x + 4 * ((N : ℝ) / x + 2) * (1 / 2 : ℝ) ^ V))
  | 0, _ => by
    refine ⟨(ptEncl zero, ptEncl zero), rfl, ?_⟩
    rw [sum_range_zero, Nat.cast_zero, zero_mul]
    exact ⟨⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simp⟩,
      ⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simp⟩⟩
  | δ + 1, hδ => by
    have hV0 : V ≠ 0 := by omega
    have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
    have hu := half_pow_le_4096 hV
    obtain ⟨H, hH, hW⟩ := cpsiHarm_at hV hx hr0 hr hf N hsmall δ (by omega)
    set c := (38 * r + 138 * (1 / 2 : ℝ) ^ V) / x + 4 * ((N : ℝ) / x + 2) * (1 / 2 : ℝ) ^ V with hc
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have hδN : ((δ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hδ
    have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hz : (⟨x, bv⟩ : ℂ) + δ ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
      linarith
    obtain ⟨hlt, hinv⟩ := RC.inv hV0 (by linarith) (hf δ) hz hr0 hr
    have hn : ‖((⟨x, bv⟩ : ℂ) + δ)⁻¹‖ ≤ x⁻¹ := by
      rw [norm_inv]
      have hre : x ≤ ‖(⟨x, bv⟩ : ℂ) + δ‖ := by
        have h := Complex.re_le_norm ((⟨x, bv⟩ : ℂ) + δ)
        simp only [Complex.add_re, Complex.natCast_re] at h
        linarith
      exact inv_anti₀ hx hre
    have hr' : 0 ≤ 38 * r + 138 * (1 / 2 : ℝ) ^ V := by positivity
    have hinv' : CW (cInv V (cgamY V X B δ)) ((⟨x, bv⟩ : ℂ) + δ)⁻¹ ((38 * r + 138 * (1 / 2 : ℝ) ^ V) / x) :=
      CW.mono hinv (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hn hr')
    have hS := norm_sum_inv_le (bv := bv) hx (δ + 1)
    rw [sum_range_succ, one_div ((⟨x, bv⟩ : ℂ) + δ)] at hS
    have hSN : ((δ + 1 : ℕ) : ℝ) / x ≤ N / x := div_le_div_of_nonneg_right hδN hx.le
    have hle : (38 * r + 138 * (1 / 2 : ℝ) ^ V) / x ≤ c := by
      rw [hc]
      have : 0 ≤ 4 * ((N : ℝ) / x + 2) * (1 / 2 : ℝ) ^ V := by positivity
      linarith
    have hsum1 : (δ : ℝ) * c + c ≤ 1 := by
      have : ((δ + 1 : ℕ) : ℝ) * c ≤ N * c := mul_le_mul_of_nonneg_right hδN hc0
      push_cast at this
      linarith
    have hadd := CW.add hV0 hW hinv' (B := (N : ℝ) / x + 2) (by linarith)
    refine ⟨cAdd V H (cInv V (cgamY V X B δ)), ?_, ?_⟩
    · rw [cpsiHarm, hH]
      simp only
      rw [ite_eq_left (by exact hlt)]
      rfl
    · rw [sum_range_succ, one_div ((⟨x, bv⟩ : ℂ) + δ)]
      refine hadd.mono (le_of_eq ?_)
      push_cast
      rw [hc]
      ring

/-! ### The main term -/

/-- The parts of `Log y − 1/(2y)` for `y = t + ib`, `t > 0`. -/
theorem psiMain_parts {t b : ℝ} (ht : 0 < t) :
    (Complex.log ⟨t, b⟩ - 1 / (2 * (⟨t, b⟩ : ℂ))).re = Real.log (t * t + b * b) / 2 - t / (t * t + b * b) / 2 ∧
      (Complex.log ⟨t, b⟩ - 1 / (2 * (⟨t, b⟩ : ℂ))).im = Real.arctan (b / t) - -b / (t * t + b * b) / 2 := by
  have hinv : (1 : ℂ) / (2 * (⟨t, b⟩ : ℂ)) = ⟨t / (t * t + b * b) / 2, -b / (t * t + b * b) / 2⟩ := by
    rw [one_div, mul_inv]
    apply Complex.ext
    · simp [Complex.inv_re, Complex.normSq_mk]
      ring
    · simp [Complex.inv_im, Complex.normSq_mk]
      ring
  constructor
  · rw [Complex.sub_re, hinv, Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), Complex.normSq_mk]
  · rw [Complex.sub_im, hinv, Complex.log_im, arg_of_re_pos (by simpa using ht)]

section Fam

variable {V : ℕ → ℕ} {X B : ℕ → Encl} {x b : ℝ}

/-- **The main term of `ψ`**: its enclosure has a geometrically small width. -/
theorem CoreFam.psiMain (F : CoreFam V X B x b) :
    ∃ ε : ℕ → ℝ, GS ε ∧
      PB (fun w => ‖Complex.log ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)) - 1 / (2 * ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)))‖) ∧
      ∀ᶠ w in atTop, CW (cpsiMain (V w) (cgamY (V w) (X w) (B w) (famShift V X B w)))
        (Complex.log ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)) - 1 / (2 * ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)))) (ε w) := by
  have hV := F.hV
  have hb := F.hb
  set t : ℕ → ℝ := fun w => x + (famShift V X B w : ℝ) with ht
  set n : ℕ → ℝ := fun w => t w * t w + b * b with hn
  have ht1 : ∀ᶠ w in atTop, 1 ≤ t w := by
    filter_upwards [F.shift, eventually_ge_atTop 4] with w h1 h2
    have : (4 : ℝ) ≤ w := by exact_mod_cast h2
    linarith [h1.1]
  have hn1 : ∀ᶠ w in atTop, 1 ≤ n w := by
    filter_upwards [ht1] with w h1
    nlinarith [mul_pos hb hb]
  have hB := F.awB
  have hY : AW (fun w => Encl.add (V w) (X w) (Encl.nat (famShift V X B w))) t := AW.add hV F.awX (AW.nat F.shift_pb)
  have hN : AW (fun w => Encl.add (V w)
      (enclMulAny (V w) (Encl.add (V w) (X w) (Encl.nat (famShift V X B w))) (Encl.add (V w) (X w) (Encl.nat (famShift V X B w))))
      (enclMulAny (V w) (B w) (B w))) n := AW.add hV (AW.mulAny hV hY hY) (AW.mulAny hV hB hB)
  have hNL := hN.toLW hn1
  have hlre := (LW.ln hV F.hVpb hNL (G := fun w => n w + |Real.log (b * b)|) (hN.1.add (PB.const _)) fun w =>
    abs_log_le (mul_pos hb hb) (by nlinarith [mul_self_nonneg (t w)])).half
  have hq := AW.divPos hV hB hY ht1
  have hlim := AW.mono hV hq roundsOn_atan Real.arctan_strictMono.monotone (K := 1) (Bf := 2)
    (fun s r h => by simpa using arctan_sub_le h) zero_le_one abs_arctan_le_two
  have R1 := AW.sub hV hlre (AW.divPos hV hY hN hn1).half
  have R2 := AW.sub hV hlim (AW.divPos hV hB.negE hN hn1).half
  obtain ⟨pb1, ε1, g1, e1⟩ := R1
  obtain ⟨pb2, ε2, g2, e2⟩ := R2
  have hz : ∀ w, ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)) = ⟨t w, b⟩ := fun w => by
    apply Complex.ext <;> simp [ht]
  refine ⟨fun w => ε1 w + ε2 w, g1.add g2, ?_, ?_⟩
  · refine (pb1.abs.add pb2.abs).of_eventually_le ?_
    filter_upwards [ht1] with w h1
    obtain ⟨p1, p2⟩ := psiMain_parts (t := t w) (b := b) (by linarith)
    rw [hz w, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    rw [p1, p2]
  · filter_upwards [ht1, e1, e2] with w h1 k1 k2
    obtain ⟨p1, p2⟩ := psiMain_parts (t := t w) (b := b) (by linarith)
    rw [hz w]
    constructor
    · rw [p1]
      exact k1.mono (by linarith [k2.width_nonneg])
    · rw [p2]
      exact k2.mono (by linarith [k1.width_nonneg])

/-- **Without the reflection the enclosure of `ψ(x + ib)` converges.** -/
theorem CoreFam.psiDirect (F : CoreFam V X B x b) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      cpsiDirect (V w) w (X w) (B w) = some (Q w) ∧ CW (Q w) (Complex.digamma ⟨x, b⟩) (ε w) := by
  have hV := F.hV
  have hx := F.hx
  obtain ⟨K, S, εS, εe, ρb, G, hK0, tε, tG, hpre⟩ := F.pre
  obtain ⟨εm, gm, pbm, hm⟩ := F.psiMain
  obtain ⟨Cb, -, hBe⟩ := F.hB
  have gu := GS.half_pow hV
  have pbδ := F.shift_pb
  -- the width of the sum of the shift
  obtain ⟨cH, hcH⟩ : ∃ cH : ℕ → ℝ, cH = fun w => (38 * (K * (1 / 2 : ℝ) ^ V w) + 138 * (1 / 2 : ℝ) ^ V w) / x
      + 4 * ((famShift V X B w : ℝ) / x + 2) * (1 / 2 : ℝ) ^ V w := ⟨_, rfl⟩
  have gcH : GS cH := by
    rw [hcH]
    have g1 : GS fun w => (38 * (K * (1 / 2 : ℝ) ^ V w) + 138 * (1 / 2 : ℝ) ^ V w) / x :=
      (((gu.const_mul K).const_mul 38).add (gu.const_mul 138)).const_mul (1 / x) |>.congr fun w => by ring
    have g2 : GS fun w => 4 * ((famShift V X B w : ℝ) / x + 2) * (1 / 2 : ℝ) ^ V w :=
      GS.pb_mul (((pbδ.div_const x).add (PB.const 2)).const_mul 4) gu
    exact g1.add g2
  have gH : GS fun w => (famShift V X B w : ℝ) * cH w := GS.pb_mul pbδ gcH
  -- the bound of the values
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℕ → ℝ, Bd = fun w =>
      ‖Complex.log ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)) - 1 / (2 * ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)))‖
        + (famShift V X B w : ℝ) / x + 6 := ⟨_, rfl⟩
  have pbBd : PB Bd := by rw [hBd]; exact (pbm.add (pbδ.div_const x)).add (PB.const _)
  have gB : GS fun w => 4 * Bd w * (1 / 2 : ℝ) ^ V w := GS.pb_mul (pbBd.const_mul 4) gu
  have gK : GS fun w => K * (1 / 2 : ℝ) ^ V w := gu.const_mul K
  have tsum : Tendsto (fun w => εm w + 7 * εe w + 4 * Bd w * (1 / 2 : ℝ) ^ V w + (famShift V X B w : ℝ) * cH w
      + 4 * Bd w * (1 / 2 : ℝ) ^ V w) atTop (𝓝 0) := by
    have h1 := ((gm.add gB).add gH).add gB
    have h2 := h1.tendsto.add (tε.const_mul 7)
    refine tendsto_zero_congr h2 (by simp) fun w => by ring
  refine ⟨fun w => (cpsiDirect (V w) w (X w) (B w)).getD (ptEncl zero, ptEncl zero), _, tsum, ?_⟩
  filter_upwards [hpre, hm, hBe, gm.eventually_le one_pos, gB.eventually_le one_pos, gH.eventually_le one_pos,
    gK.eventually_le (by norm_num : (0 : ℝ) < 1 / 64), tε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 7))]
    with w ⟨hXe, hxl, hf, Hμ, _, hSW, hεle, _, _⟩ hmw hBw hεm hBu hHs hK64 hεe
  set δ := famShift V X B w with hδ
  have hδe : cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) = δ := rfl
  rw [hδe] at Hμ hSW hεle
  set y := cgamY (V w) (X w) (B w) δ with hy
  set yv : ℂ := (⟨x, b⟩ : ℂ) + (δ : ℕ) with hyv
  have hVw : 64 ≤ V w := by have := hV w; omega
  have hV0 : V w ≠ 0 := by omega
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V w := by positivity
  obtain ⟨h2, h3, -, -⟩ := Hμ.width
  have hν := Hμ.psiNu_width
  have hσ0 : 0 ≤ muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w) := by
    have := hν.nonneg
    linarith
  have hσ : muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w) ≤ εe w := by
    have h0 := hSW.nonneg
    have h1 : 0 ≤ 4 * (‖CGamma.stirlingMain yv‖ + 21 / 10 + εS w
        + muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w)) * (1 / 2 : ℝ) ^ V w := by positivity
    linarith
  have hν' : CW (cpsiNu (V w) w (cgamTermCount w (X w) (B w)) y) (CGamma.psiNuC yv) (7 * εe w) := hν.mono (by linarith)
  have hεe' : 7 * εe w ≤ 1 := by linarith
  have hKr0 : 0 ≤ K * (1 / 2 : ℝ) ^ V w := by positivity
  obtain ⟨H, hH, hHW⟩ := cpsiHarm_at hVw hx hKr0 ((le_abs_self _).trans hK64) hf δ
    (by
      have := (le_abs_self _).trans hHs
      rw [hcH] at this
      exact this) δ le_rfl
  have hHW' : CW H (∑ j ∈ range δ, 1 / ((⟨x, b⟩ : ℂ) + j)) ((δ : ℝ) * cH w) := by
    rw [hcH]
    exact hHW
  have hdir : cpsiDirect (V w) w (X w) (B w) = some (cSub (V w) (cAdd (V w) (cpsiMain (V w) y)
      (cpsiNu (V w) w (cgamTermCount w (X w) (B w)) y)) H) := by
    unfold cpsiDirect
    rw [hδe, ite_eq_left (by rw [hxl, h2, h3]; rfl), hH]
  rw [hdir]
  refine ⟨rfl, ?_⟩
  simp only [Option.getD_some]
  -- the values
  have hre1 : 1 ≤ yv.re := by linarith [Hμ.hre, Hμ.him]
  have hn1 : 1 ≤ ‖yv‖ := hre1.trans (Complex.re_le_norm yv)
  have hT2 : ‖CGamma.psiNuC yv‖ ≤ 1 := by
    have hN := CGamma.psiNuC_eq_sum_add (le_refl 1) yv
    rw [show (1 : ℕ) - 1 = 0 from rfl, range_zero, sum_empty, zero_add] at hN
    have hR := CGamma.norm_psiRem_le (le_refl 1) (by linarith : 0 < yv.re)
    rw [hN]
    refine hR.trans ?_
    have hU : 2 * ‖yv‖ / (‖yv‖ + yv.re) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hU0 : 0 ≤ 2 * ‖yv‖ / (‖yv‖ + yv.re) := by positivity
    have hpw : (2 * ‖yv‖ / (‖yv‖ + yv.re)) ^ (1 + 1) ≤ 4 := by
      calc (2 * ‖yv‖ / (‖yv‖ + yv.re)) ^ (1 + 1) ≤ 2 ^ (1 + 1) := pow_le_pow_left₀ hU0 hU _
        _ = 4 := by norm_num
    have hc : psiCoeffT 1 / ‖yv‖ ^ (2 * 1) ≤ 1 / 12 := by
      rw [psiCoeffT_one]
      exact div_le_self (by norm_num) (one_le_pow₀ hn1)
    have hc0 : 0 ≤ psiCoeffT 1 / ‖yv‖ ^ (2 * 1) := by
      have := psiCoeffT_pos (le_refl 1)
      positivity
    nlinarith
  have hT3 := norm_sum_inv_le (bv := b) hx δ
  have hBdw : Bd w = ‖Complex.log yv - 1 / (2 * yv)‖ + (δ : ℝ) / x + 6 := by rw [hBd]
  have hδx : 0 ≤ (δ : ℝ) / x := by positivity
  have hεm1 := (le_abs_self _).trans hεm
  have hBu1 := (le_abs_self _).trans hBu
  have hadd := CW.add hV0 hmw hν' (B := Bd w) (by
    have := norm_add_le (Complex.log yv - 1 / (2 * yv)) (CGamma.psiNuC yv)
    linarith)
  have hsub := CW.sub hV0 hadd hHW' (B := Bd w) (by
    have h1 := norm_sub_le (Complex.log yv - 1 / (2 * yv) + CGamma.psiNuC yv) (∑ j ∈ range δ, 1 / ((⟨x, b⟩ : ℂ) + j))
    have h2 := norm_add_le (Complex.log yv - 1 / (2 * yv)) (CGamma.psiNuC yv)
    have h3 := (le_abs_self _).trans hHs
    linarith)
  have hspec := cpsiDirect_spec hVw hXe hBw.isEncl hdir
  exact (CW.retarget hsub hspec.2)

end Fam

/-! ### The reflection formula -/

/-- **The circular functions of the reflection at one working precision**: the tests succeed and the widths are small. -/
theorem cgamTrigPi_at {W : ℕ} (hW : 64 ≤ W) {A A' : Encl} {D ε₀ : ℝ} (hA : AEncl0 A D ε₀) (hA' : AEncl0 A' (1 / 2 - D) ε₀)
    (h1 : AEncl (piMul W A) (D * Real.pi) ε₀) (h2 : AEncl (piMul W A') ((1 / 2 - D) * Real.pi) ε₀)
    (hu : (1 / 2 : ℝ) ^ W ≤ ε₀) (hε : ε₀ ≤ 1 / 100) :
    ∃ sθ cθ : Encl, cgamTrigPi W A A' = some (sθ, cθ) ∧ AEncl sθ (Real.sin (Real.pi * D)) (5 * ε₀) ∧
      AEncl cθ (Real.cos (Real.pi * D)) (5 * ε₀) := by
  have hW0 : W ≠ 0 := by omega
  have : NeZero W := ⟨hW0⟩
  have hε0 : 0 ≤ ε₀ := h1.width_nonneg
  have hpi := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  obtain ⟨pl, hpl, hpl0⟩ : ∃ pl : ℝ, (clampNonneg (Encl.pi W).1).toVal = some (pl : EReal) ∧ 0 ≤ pl := by
    obtain ⟨l, h, hl, -⟩ := LEncl.pi hW
    obtain ⟨c, hc, hc0, -, -⟩ := clampNonneg_spec hl
    exact ⟨c, hc, hc0⟩
  have lower : ∀ {A₀ : Encl} {D₀ e : ℝ}, AEncl0 A₀ D₀ e → le zero (piMul W A₀).1 = true := fun {A₀ D₀ e} hA₀ => by
    obtain ⟨l, h, hl, hh, l0, -⟩ := hA₀
    obtain ⟨r, hr, hr0⟩ := mulPos_lower_nonneg hW0 (a := A₀) (b := (clampNonneg (Encl.pi W).1, (Encl.pi W).2)) hl hpl l0 hpl0
    exact (le_eq_true_iff toVal_zero_real hr).mpr hr0
  have upper : ∀ {θ : Encl} {t : ℝ}, AEncl θ t ε₀ → t ≤ 17 / 20 → le θ.2 one = true := fun {θ t} hθ ht => by
    obtain ⟨l, h, hl, hh, k1, k2, k3⟩ := hθ
    exact (le_eq_true_iff hh toVal_one').mpr (by linarith)
  obtain ⟨l, h, hl, hh, l0, k1, k2, k3⟩ := id hA
  by_cases hq : le A.2 quarterF = true
  · have hh4 : h ≤ 1 / 4 := (le_eq_true_iff hh toVal_quarterF).mp hq
    have t0 := lower hA
    have t1 := upper h1 (by nlinarith)
    obtain ⟨w1, w2⟩ := sinCos_unit_width hW0 h1 t0 t1
    refine ⟨monoEncl sinPrecRound (piMul W A) W, antiEncl cosPrecRound (piMul W A) W, ?_, ?_, ?_⟩
    · unfold cgamTrigPi
      rw [ite_eq_left hq, ite_eq_left (by rw [t0, t1]; rfl)]
    · rw [mul_comm]
      exact w1.mono (by linarith)
    · rw [mul_comm]
      exact w2.mono (by linarith)
  · have hh4 : 1 / 4 < h := not_le.mp fun hle => hq ((le_eq_true_iff hh toVal_quarterF).mpr hle)
    have t0 := lower hA'
    have t1 := upper h2 (by nlinarith)
    obtain ⟨w1, w2⟩ := sinCos_unit_width hW0 h2 t0 t1
    have e : (1 / 2 - D) * Real.pi = Real.pi / 2 - Real.pi * D := by ring
    rw [e, Real.sin_pi_div_two_sub] at w1
    rw [e, Real.cos_pi_div_two_sub] at w2
    refine ⟨antiEncl cosPrecRound (piMul W A') W, monoEncl sinPrecRound (piMul W A') W, ?_, w2.mono (by linarith),
      w1.mono (by linarith)⟩
    unfold cgamTrigPi
    rw [ite_eq_right hq, ite_eq_left (by rw [t0, t1]; rfl)]

/-- **The hyperbolic functions of the reflection at one working precision.** -/
theorem cpsiHyp_at {W : ℕ} (hW : 64 ≤ W) {B : Encl} {bv ε₀ : ℝ} (hH : AEncl (Encl.mul W B (Encl.pi W)) (bv * Real.pi) ε₀)
    (hHpos : IsEnclPos (Encl.mul W B (Encl.pi W)) (bv * Real.pi)) (hu : (1 / 2 : ℝ) ^ W ≤ ε₀) (hε : ε₀ ≤ 1 / 100) :
    AEncl (monoEncl sinhPrecRound (Encl.mul W B (Encl.pi W)) W) (Real.sinh (bv * Real.pi)) (5 * Real.exp (bv * Real.pi + 1) * ε₀) ∧
      AEncl (monoEncl coshPrecRound (Encl.mul W B (Encl.pi W)) W) (Real.cosh (bv * Real.pi))
        (5 * Real.exp (bv * Real.pi + 1) * ε₀) := by
  have hW0 : W ≠ 0 := by omega
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
  have hε0 : 0 ≤ ε₀ := hu0.trans hu
  set cc := bv * Real.pi + 1 with hcc
  set Kc := Real.exp cc with hKc
  have hKc1 : 1 ≤ Kc := Real.one_le_exp (by
    have := pos_of_isEnclPos hHpos
    linarith)
  have hEnds : EndsIn (Encl.mul W B (Encl.pi W)) (bv * Real.pi) (Set.Icc (0 : ℝ) cc) := endsIn_icc hH hHpos (by linarith)
  have chW := monoEncl_w (roundsOn_cosh.mono (Set.subset_univ _)) (monotoneOn_cosh.mono Set.Icc_subset_Ici_self) hH hEnds hW0
    (K := Kc) (Bf := Kc) (fun s _ t ht hst => cosh_sub_le hst ht.2) (by linarith) fun s hs => cosh_le_exp hs.1 hs.2
  have shW := monoEncl_w (roundsOn_sinh.mono (Set.subset_univ _)) ((Real.sinh_strictMono.monotone.monotoneOn _).mono
    (Set.subset_univ _)) hH hEnds hW0 (K := Kc) (Bf := Kc) (fun s hs t ht hst => sinh_sub_le hs.1 hst ht.2) (by linarith)
    fun s hs => sinh_le_exp hs.1 hs.2
  have hKε : Kc * ε₀ + 4 * Kc * (1 / 2 : ℝ) ^ W ≤ 5 * Kc * ε₀ := by nlinarith
  exact ⟨shW.mono hKε, chW.mono hKε⟩

section FamRefl

variable {V : ℕ → ℕ} {X B : ℕ → Encl} {b : ℝ}

/-- **With the reflection the enclosure of `ψ(a + ib)` converges**: `X w` encloses `1 − a`, and `a = k + d`. -/
theorem CoreFam.psiBox_refl {a : ℝ} (F : CoreFam V X B (1 - a) b) {A A' : ℕ → Encl} {d : ℝ} {k : ℤ} {neg : Bool} (hav : a = k + d)
    (hneg : if neg then d ≤ 0 else 0 ≤ d)
    (hA : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A w) |d| (ε w))
    (hA' : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A' w) (1 / 2 - |d|) (ε w)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      cpsiBoxE (V w) w true (X w) (B w) neg (A w) (A' w) = some (Q w) ∧ CW (Q w) (Complex.digamma ⟨a, b⟩) (ε w) := by
  have hV := F.hV
  have hb := F.hb
  obtain ⟨L, εd, tεd, hL⟩ := F.psiDirect
  obtain ⟨Cx, -, hXe⟩ := F.hX
  obtain ⟨Cb, -, hBe⟩ := F.hB
  obtain ⟨εA, gA, eA⟩ := hA
  obtain ⟨εA', gA', eA'⟩ := hA'
  have gu := GS.half_pow hV
  have hπ : AW (fun w => Encl.pi (V w)) fun _ => Real.pi := (LW.pi hV).toAW (PB.const _)
  have aA : AW A fun _ => |d| := ⟨PB.const _, εA, gA, eA.mono fun w h => h.toA⟩
  have aA' : AW A' fun _ => 1 / 2 - |d| := ⟨PB.const _, εA', gA', eA'.mono fun w h => h.toA⟩
  obtain ⟨-, ε1, g1, e1⟩ := AW.mulPosClamp hV aA hπ (Eventually.of_forall fun _ => Real.pi_pos.le)
  obtain ⟨-, ε2, g2, e2⟩ := AW.mulPosClamp hV aA' hπ (Eventually.of_forall fun _ => Real.pi_pos.le)
  have H := LW.mul hV (F.awB.toLW_of_pos F.hb (Eventually.of_forall fun _ => le_rfl)) (LW.pi hV)
  obtain ⟨-, εH, gH, eH⟩ := H.toAW (PB.const _)
  obtain ⟨lH, glH, elH⟩ := H
  have g0 : GS fun w => εA w + εA' w + ε1 w + ε2 w + εH w + (1 / 2 : ℝ) ^ V w :=
    ((((gA.add gA').add g1).add g2).add gH).add gu
  -- the four functions as families
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Encl, s = fun w => ((cgamTrigPi (V w) (A w) (A' w)).getD (ptEncl zero, ptEncl zero)).1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Encl, c = fun w => ((cgamTrigPi (V w) (A w) (A' w)).getD (ptEncl zero, ptEncl zero)).2 := ⟨_, rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ sh : ℕ → Encl, sh = fun w => monoEncl sinhPrecRound (Encl.mul (V w) (B w) (Encl.pi (V w))) (V w) := ⟨_, rfl⟩
  obtain ⟨ch, hch⟩ : ∃ ch : ℕ → Encl, ch = fun w => monoEncl coshPrecRound (Encl.mul (V w) (B w) (Encl.pi (V w))) (V w) := ⟨_, rfl⟩
  have key : ∀ᶠ w in atTop, cgamTrigPi (V w) (A w) (A' w) = some (s w, c w) ∧
      AEncl (s w) (Real.sin (Real.pi * |d|)) (5 * (εA w + εA' w + ε1 w + ε2 w + εH w + (1 / 2 : ℝ) ^ V w)) ∧
      AEncl (c w) (Real.cos (Real.pi * |d|)) (5 * (εA w + εA' w + ε1 w + ε2 w + εH w + (1 / 2 : ℝ) ^ V w)) ∧
      AEncl (sh w) (Real.sinh (b * Real.pi))
        (5 * Real.exp (b * Real.pi + 1) * (εA w + εA' w + ε1 w + ε2 w + εH w + (1 / 2 : ℝ) ^ V w)) ∧
      AEncl (ch w) (Real.cosh (b * Real.pi))
        (5 * Real.exp (b * Real.pi + 1) * (εA w + εA' w + ε1 w + ε2 w + εH w + (1 / 2 : ℝ) ^ V w)) := by
    filter_upwards [eA, eA', e1, e2, eH, elH, g0.eventually_le (by norm_num : (0 : ℝ) < 1 / 100)] with w kA kA' k1 k2 kH kL k0
    have n1 := kA.toA.width_nonneg
    have n2 := kA'.toA.width_nonneg
    have n3 := k1.width_nonneg
    have n4 := k2.width_nonneg
    have n5 := kH.width_nonneg
    have n6 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V w := by positivity
    have hVw : 64 ≤ V w := by have := hV w; omega
    obtain ⟨sθ, cθ, hT, w1, w2⟩ := cgamTrigPi_at hVw (kA.mono (by linarith)) (kA'.mono (by linarith))
      (k1.mono (by linarith)) (k2.mono (by linarith)) (by linarith) ((le_abs_self _).trans k0)
    obtain ⟨w3, w4⟩ := cpsiHyp_at hVw (kH.mono (by linarith)) kL.2.isEnclPos (by linarith) ((le_abs_self _).trans k0)
    have es : s w = sθ := by rw [hs]; simp only [hT, Option.getD_some]
    have ec : c w = cθ := by rw [hc]; simp only [hT, Option.getD_some]
    refine ⟨by rw [es, ec]; exact hT, by rw [es]; exact w1, by rw [ec]; exact w2, by rw [hsh]; exact w3, by rw [hch]; exact w4⟩
  have aS : AW s fun _ => Real.sin (Real.pi * |d|) :=
    ⟨PB.const _, _, g0.const_mul 5, key.mono fun w h => h.2.1⟩
  have aC : AW c fun _ => Real.cos (Real.pi * |d|) :=
    ⟨PB.const _, _, g0.const_mul 5, key.mono fun w h => h.2.2.1⟩
  have aSh : AW sh fun _ => Real.sinh (b * Real.pi) :=
    ⟨PB.const _, _, g0.const_mul (5 * Real.exp (b * Real.pi + 1)), key.mono fun w h => h.2.2.2.1⟩
  have aCh : AW ch fun _ => Real.cosh (b * Real.pi) :=
    ⟨PB.const _, _, g0.const_mul (5 * Real.exp (b * Real.pi + 1)), key.mono fun w h => h.2.2.2.2⟩
  have hshpos : 0 < Real.sinh (b * Real.pi) := Real.sinh_pos_iff.mpr (mul_pos hb Real.pi_pos)
  have hm : 0 < Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi) := mul_pos hshpos hshpos
  have aDen := AW.add hV (AW.mulAny hV aS aS) (AW.mulAny hV aSh aSh)
  have hmle : ∀ᶠ w : ℕ in atTop, Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)
      ≤ Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi) :=
    Eventually.of_forall fun _ => by nlinarith [mul_self_nonneg (Real.sin (Real.pi * |d|))]
  have aR := AW.mulPosClamp hV (AW.divPosOf hV (AW.mulAny hV aS aC) aDen hm hmle (PB.const _)) hπ
    (Eventually.of_forall fun _ => Real.pi_pos.le)
  have aI := AW.mulPosClamp hV (AW.divPosOf hV (AW.mulAny hV aSh aCh) aDen hm hmle (PB.const _)) hπ
    (Eventually.of_forall fun _ => Real.pi_pos.le)
  obtain ⟨-, εR, gR, eR⟩ := aR
  obtain ⟨-, εI, gI, eI⟩ := aI
  obtain ⟨-, εD, gD, eD⟩ := aDen
  -- the bound of the values
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = ‖Complex.digamma ⟨1 - a, b⟩‖
      + |Real.sin (Real.pi * |d|) * Real.cos (Real.pi * |d|)
          / (Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)) * Real.pi|
      + |Real.sinh (b * Real.pi) * Real.cosh (b * Real.pi)
          / (Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)) * Real.pi|
      + 2 := ⟨_, rfl⟩
  have tsum : Tendsto (fun w => εd w + εR w + εI w + 4 * Bc * (1 / 2 : ℝ) ^ V w) atTop (𝓝 0) := by
    have h1 := (gR.add gI).add (gu.const_mul (4 * Bc))
    have h2 := tεd.add h1.tendsto
    refine tendsto_zero_congr h2 (by simp) fun w => by ring
  refine ⟨fun w => (cpsiBoxE (V w) w true (X w) (B w) neg (A w) (A' w)).getD (ptEncl zero, ptEncl zero), _, tsum, ?_⟩
  filter_upwards [hL, hXe, hBe, eA, eA', key, eR, eI, eD, F.lt_zero_B, gR.eventually_le one_pos, gI.eventually_le one_pos,
    gD.eventually_le (half_pos hm), tεd.eventually (ge_mem_nhds one_pos)]
    with w hLw hXw hBw kA kA' kT kR kI kD hB0 hεR hεI hεD hεd
  have hVw : 64 ≤ V w := by have := hV w; omega
  have hV0 : V w ≠ 0 := by omega
  have : NeZero (V w) := ⟨hV0⟩
  have hden : lt zero (cNorm (V w) (s w, sh w)).1 = true := by
    obtain ⟨l, h, hl, hh, k1, k2, k3⟩ := kD
    have := (le_abs_self _).trans hεD
    have hl0 : 0 < l := by nlinarith [mul_self_nonneg (Real.sin (Real.pi * |d|))]
    exact (lt_eq_true_iff toVal_zero_real hl).mpr hl0
  have hbox : cpsiBoxE (V w) w true (X w) (B w) neg (A w) (A' w)
      = some (if neg then
            Encl.add (V w) (L w).1 (piMul (V w) (Encl.divPos (V w) (enclMulAny (V w) (s w) (c w)) (cNorm (V w) (s w, sh w))))
          else
            Encl.sub (V w) (L w).1 (piMul (V w) (Encl.divPos (V w) (enclMulAny (V w) (s w) (c w)) (cNorm (V w) (s w, sh w)))),
          Encl.sub (V w) (piMul (V w) (Encl.divPos (V w) (enclMulAny (V w) (sh w) (ch w)) (cNorm (V w) (s w, sh w)))) (L w).2) := by
    unfold cpsiBoxE
    rw [ite_eq_left hB0, ite_eq_left rfl, hLw.1, kT.1]
    simp only
    have e1 : monoEncl sinhPrecRound (Encl.mul (V w) (B w) (Encl.pi (V w))) (V w) = sh w := by rw [hsh]
    have e2 : monoEncl coshPrecRound (Encl.mul (V w) (B w) (Encl.pi (V w))) (V w) = ch w := by rw [hch]
    rw [e1, e2, ite_eq_left hden]
  have hspec := cpsiBoxE_spec_refl hVw hXw.isEncl hBw.isEncl hav hneg kA.toA.isEncl kA'.toA.isEncl hbox
  rw [hbox]
  refine ⟨rfl, ?_⟩
  simp only [Option.getD_some]
  have hεR1 := (le_abs_self _).trans hεR
  have hεI1 := (le_abs_self _).trans hεI
  have hLre := hLw.2.1
  have hLim := hLw.2.2
  have hre := Complex.abs_re_le_norm (Complex.digamma ⟨1 - a, b⟩)
  have him := Complex.abs_im_le_norm (Complex.digamma ⟨1 - a, b⟩)
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V w := by positivity
  have n1 := kR.width_nonneg
  have n2 := kI.width_nonneg
  have n3 := hLre.width_nonneg
  have hsp1 := hspec.1
  have hsp2 := hspec.2
  constructor
  · cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsp1 ⊢
      have := hLre.sub (w := V w) kR (B := Bc) (by
        rw [hBc]
        have := abs_sub (Complex.digamma ⟨1 - a, b⟩).re (Real.sin (Real.pi * |d|) * Real.cos (Real.pi * |d|)
          / (Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)) * Real.pi)
        have hp := abs_nonneg (Real.sinh (b * Real.pi) * Real.cosh (b * Real.pi)
          / (Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)) * Real.pi)
        linarith)
      exact AEncl.retarget (this.mono (by nlinarith)) hsp1
    · simp only [↓reduceIte] at hsp1 ⊢
      have := hLre.add (w := V w) kR (B := Bc) (by
        rw [hBc]
        have := abs_add_le (Complex.digamma ⟨1 - a, b⟩).re (Real.sin (Real.pi * |d|) * Real.cos (Real.pi * |d|)
          / (Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)) * Real.pi)
        have hp := abs_nonneg (Real.sinh (b * Real.pi) * Real.cosh (b * Real.pi)
          / (Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)) * Real.pi)
        linarith)
      exact AEncl.retarget (this.mono (by nlinarith)) hsp1
  · have := kI.sub (w := V w) hLim (B := Bc) (by
      rw [hBc]
      have := abs_sub (Real.sinh (b * Real.pi) * Real.cosh (b * Real.pi)
        / (Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)) * Real.pi)
        (Complex.digamma ⟨1 - a, b⟩).im
      have hp := abs_nonneg (Real.sin (Real.pi * |d|) * Real.cos (Real.pi * |d|)
        / (Real.sin (Real.pi * |d|) * Real.sin (Real.pi * |d|) + Real.sinh (b * Real.pi) * Real.sinh (b * Real.pi)) * Real.pi)
      linarith)
    exact AEncl.retarget (this.mono (by nlinarith)) hsp2

end FamRefl

/-! ### Floats -/

theorem pb_cpsiPrec (a b : AzBigExpFloat) : PB fun w => (cpsiPrec a b w : ℝ) := by
  refine ((pb_cgamPrecOf 0).add (PB.natCast.add (PB.const 8))).of_abs_le fun w => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  have h : cpsiPrec a b w ≤ cgamPrecOf 0 w + (w + 8) := by
    unfold cpsiPrec
    omega
  have : (cpsiPrec a b w : ℝ) ≤ ((cgamPrecOf 0 w + (w + 8) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- **The enclosure of `ψ(a + ib)` for floats converges**: from some working precision on it is found, and its widths tend to `0`. -/
theorem cpsiBox_conv {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      cpsiBox a b w = some (Q w) ∧ CW (Q w) (Complex.digamma ⟨av, bv⟩) (ε w) := by
  have hBf : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atTop, AEncl (ptEncl b) bv (C * (1 / 2 : ℝ) ^ cpsiPrec a b w) :=
    ⟨0, le_rfl, Eventually.of_forall fun w => ⟨bv, bv, hb, hb, le_rfl, le_rfl, by simp⟩⟩
  by_cases hhalf : le halfF a = true
  · have hx : 1 / 2 ≤ av := (le_eq_true_iff toVal_halfF ha).mp hhalf
    have F : CoreFam (cpsiPrec a b) (fun _ => ptEncl a) (fun _ => ptEncl b) av bv :=
      { hV := le_cpsiPrec a b, hVpb := pb_cpsiPrec a b, hx := by linarith, hb := hb0
        hX := ⟨0, le_rfl, Eventually.of_forall fun w => ⟨av, av, ha, ha, le_rfl, le_rfl, by simp⟩⟩, hB := hBf }
    obtain ⟨Q, ε, tε, h⟩ := F.psiDirect
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h, F.lt_zero_B] with w hw hB
    unfold cpsiBox
    rw [ite_eq_left hhalf]
    unfold cpsiBoxE
    rw [ite_eq_left hB, ite_eq_right (by simp)]
    exact hw
  · have hx : av < 1 / 2 := not_le.mp fun h => hhalf ((le_eq_true_iff toVal_halfF ha).mpr h)
    have hV0 : ∀ w, cpsiPrec a b w ≠ 0 := fun w => by have := le_cpsiPrec a b w; omega
    have hXl : ListV [one, -a] (1 - av) := (ListV.cons toVal_one' (ListV.single (toVal_neg_of_coe ha))).congr (by ring)
    have F : CoreFam (cpsiPrec a b) (fun w => sumEncl [one, -a] (cpsiPrec a b w)) (fun _ => ptEncl b) (1 - av) bv :=
      { hV := le_cpsiPrec a b, hVpb := pb_cpsiPrec a b, hx := by linarith, hb := hb0
        hX := ⟨4 * |1 - av|, by positivity, Eventually.of_forall fun w => (sumEncl_aencl hXl (hV0 w)).1⟩, hB := hBf }
    have hbig : ∀ᶠ w in atTop, ¬ le (ofAzNat (AzNat.ofNat (cpsiPrec a b w))) b = true := by
      filter_upwards [eventually_gt_atTop ⌈bv⌉₊] with w hw hc
      have h1 := (le_eq_true_iff (toVal_ofAzNat_ofNat _) hb).mp hc
      have h2 : (w : ℝ) + 64 ≤ (cpsiPrec a b w : ℝ) := by exact_mod_cast le_cpsiPrec a b w
      have h3 : bv ≤ (⌈bv⌉₊ : ℝ) := Nat.le_ceil bv
      have h4 : ((⌈bv⌉₊ : ℕ) : ℝ) < (w : ℝ) := by exact_mod_cast hw
      linarith
    by_cases hi : isInteger a = true
    · obtain ⟨k, hk⟩ := (isInteger_iff_of_toVal ha).mp hi
      obtain ⟨Q, ε, tε, h⟩ := F.psiBox_refl (k := k) (d := 0) (neg := false) (A := fun _ => ptEncl zero) (A' := fun _ => ptEncl halfF)
        (by rw [hk]; ring) (by simp)
        ⟨fun _ => 0, GS.zero, Eventually.of_forall fun w => ⟨0, 0, toVal_zero_real, toVal_zero_real, le_rfl, by simp, by simp, by simp⟩⟩
        ⟨fun _ => 0, GS.zero, Eventually.of_forall fun w =>
          ⟨1 / 2, 1 / 2, toVal_halfF, toVal_halfF, by norm_num, by simp, by simp, by simp⟩⟩
      refine ⟨Q, ε, tε, ?_⟩
      filter_upwards [h, hbig] with w hw hb'
      unfold cpsiBox
      rw [ite_eq_right hhalf, ite_eq_right hb', ite_eq_left hi]
      exact hw
    obtain ⟨hD, hneg⟩ := cgamAbsD_spec ha
    have hd := cgamNearInt_spec ha
    have hA'l : ListV (halfF :: negL (cgamAbsD a)) (1 / 2 - |av - (cgamNearInt a).toInt|) :=
      (ListV.cons toVal_halfF hD.neg).congr (by ring)
    have gu := GS.half_pow (le_cpsiPrec a b)
    obtain ⟨Q, ε, tε, h⟩ := F.psiBox_refl (k := (cgamNearInt a).toInt) (d := av - (cgamNearInt a).toInt)
      (neg := sumIsNeg [a, -(ofAzInt (cgamNearInt a))])
      (A := fun w => sumEncl (cgamAbsD a) (cpsiPrec a b w)) (A' := fun w => sumEncl (halfF :: negL (cgamAbsD a)) (cpsiPrec a b w))
      (by ring) hneg
      ⟨_, gu.const_mul _, Eventually.of_forall fun w =>
        (sumEncl_aencl hD (hV0 w)).2 (abs_nonneg _)⟩
      ⟨_, gu.const_mul _, Eventually.of_forall fun w =>
        (sumEncl_aencl hA'l (hV0 w)).2 (by linarith)⟩
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h, hbig] with w hw hb'
    unfold cpsiBox
    rw [ite_eq_right hhalf, ite_eq_right hb', ite_eq_right hi]
    exact hw

end Azurite.AzBigExpFloat
