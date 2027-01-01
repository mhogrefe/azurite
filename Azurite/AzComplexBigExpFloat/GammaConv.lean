/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaWidth
public import Azurite.AzComplexBigExpFloat.EvEncl

@[expose] public section

/-!
# The enclosure of the complex gamma function converges: the families

The lemmas of `GammaWidth.lean` at one working precision are put together for a family of enclosures `X w` and `B w` of fixed
numbers `x > 0` and `b > 0`, whose widths are multiples of `2^(−V w)` (`CoreFam`):

* `CoreFam.main`: the main term `(y − ½) Log y − y + ½ ln 2π` at `y = x + δ + ib` has an enclosure with a geometrically small width,
  by the calculus of `Equiv/EnclGeom.lean`, although `δ` grows with `w`;
* `CoreFam.pre`: from some `w` on the hypotheses of the core hold, with a width of Stirling's exponent that tends to `0`; it is shared
  with the logarithm of `Γ` (`LnGammaConv.lean`);
* `CoreFam.core`: the tests of `cgamCore` succeed from some `w` on, and the relative widths of `E` and `P` tend to `0`;
* `cgamBoxE_conv_direct`, `cgamBoxE_conv_refl`: the same for the enclosure of `Γ`, with absolute widths;
* `cgamBox_conv`: for floats.
-/

namespace Azurite.AzBigExpFloat

open Finset Filter Topology
open Complex (I)

/-- A family of enclosures of `x > 0` and `b > 0` with widths that are multiples of `2^(−V w)`. -/
structure CoreFam (V : ℕ → ℕ) (X B : ℕ → Encl) (x b : ℝ) : Prop where
  hV : ∀ w, w + 64 ≤ V w
  hVpb : PB fun w => (V w : ℝ)
  hx : 0 < x
  hb : 0 < b
  hX : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atTop, AEncl (X w) x (C * (1 / 2 : ℝ) ^ V w)
  hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atTop, AEncl (B w) b (C * (1 / 2 : ℝ) ^ V w)

/-- The shift at the working precision `w`. -/
def famShift (V : ℕ → ℕ) (X B : ℕ → Encl) (w : ℕ) : ℕ := cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w)

section Fam

variable {V : ℕ → ℕ} {X B : ℕ → Encl} {x b : ℝ}

theorem CoreFam.awX (F : CoreFam V X B x b) : AW X fun _ => x := by
  obtain ⟨C, -, h⟩ := F.hX
  exact ⟨PB.const x, fun w => C * (1 / 2 : ℝ) ^ V w, (GS.half_pow F.hV).const_mul C, h⟩

theorem CoreFam.awB (F : CoreFam V X B x b) : AW B fun _ => b := by
  obtain ⟨C, -, h⟩ := F.hB
  exact ⟨PB.const b, fun w => C * (1 / 2 : ℝ) ^ V w, (GS.half_pow F.hV).const_mul C, h⟩

theorem posExpNat_le (e : AzInt) : posExpNat e ≤ e.abs.toNat := by
  unfold posExpNat
  split_ifs <;> omega

/-- The exponents of the upper ends are bounded. -/
theorem CoreFam.exp_bound (F : CoreFam V X B x b) :
    ∃ e₀ : ℕ, ∀ᶠ w in atTop, posExpNat (max (expOf (X w).2) (expOf (B w).2)) ≤ e₀ := by
  obtain ⟨B₁, hB₁⟩ := expOf_abs_le_of_lencl F.hx
  obtain ⟨B₂, hB₂⟩ := expOf_abs_le_of_lencl F.hb
  obtain ⟨l1, g1, e1⟩ := F.awX.toLW_of_pos F.hx (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨l2, g2, e2⟩ := F.awB.toLW_of_pos F.hb (Eventually.of_forall fun _ => le_rfl)
  refine ⟨max B₁ B₂, ?_⟩
  filter_upwards [e1, e2, g1.eventually_le (by norm_num : (0 : ℝ) < 1 / 2), g2.eventually_le (by norm_num : (0 : ℝ) < 1 / 2)]
    with w k1 k2 k3 k4
  have h1 := hB₁ (X w) (l1 w) k1.2 ((le_abs_self _).trans k3)
  have h2 := hB₂ (B w) (l2 w) k2.2 ((le_abs_self _).trans k4)
  rcases max_choice (expOf (X w).2) (expOf (B w).2) with h | h
  · rw [h]; exact (posExpNat_le _).trans (h1.trans (le_max_left _ _))
  · rw [h]; exact (posExpNat_le _).trans (h2.trans (le_max_right _ _))

theorem natDiv_four_lt (w : ℕ) : (w : ℝ) / 4 < ((w / 4 : ℕ) : ℝ) + 1 := by
  have h : w < 4 * (w / 4) + 4 := by omega
  have h' : (w : ℝ) < 4 * ((w / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h
  linarith

/-- **The shift**: from some `w` on, `w/4 < x + δ` and `δ ≤ w/2 + 2`. -/
theorem CoreFam.shift (F : CoreFam V X B x b) :
    ∀ᶠ w : ℕ in atTop, (w : ℝ) / 4 < x + (famShift V X B w : ℝ) ∧ (famShift V X B w : ℝ) ≤ (w : ℝ) / 2 + 2 := by
  obtain ⟨Cx, hCx, hX⟩ := F.hX
  obtain ⟨Cb, hCb, hB⟩ := F.hB
  have hg := (GS.half_pow F.hV).const_mul Cx
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (x + b + 1))
  filter_upwards [hX, hB, hg.eventually_le (half_pos F.hx), eventually_ge_atTop N, eventually_ge_atTop 4] with w h1 h2 h3 h4 h5
  obtain ⟨xl, xh, hxl, hxh, a1, a2, a3⟩ := h1
  obtain ⟨bl, bh, hbl, hbh, b1, b2, b3⟩ := h2
  have hx := F.hx
  have hb := F.hb
  have hwN : (N : ℝ) ≤ w := by exact_mod_cast h4
  obtain ⟨p1, p2⟩ := two_pow_shiftExp h5
  have hp2 : (w : ℝ) / 4 < (2 : ℝ) ^ lnGammaShiftExp w := by
    have : ((w / 4 : ℕ) : ℝ) + 1 ≤ ((2 ^ lnGammaShiftExp w : ℕ) : ℝ) := by exact_mod_cast p2
    push_cast at this
    linarith [natDiv_four_lt w]
  have hp1 : (2 : ℝ) ^ lnGammaShiftExp w ≤ (w : ℝ) / 2 := by
    have : ((2 ^ lnGammaShiftExp w : ℕ) : ℝ) ≤ ((w / 2 : ℕ) : ℝ) := by exact_mod_cast p1
    push_cast at this
    exact this.trans Nat.cast_div_le
  have hxl0 : 0 < xl := by
    have := (le_abs_self _).trans h3
    linarith
  have hV0 : V w ≠ 0 := by have := F.hV w; omega
  obtain ⟨s1, s2⟩ := cgamShift_spec hV0 hxl hbl (h1 := by rw [pow_succ]; linarith) (h2 := by linarith)
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V w := by positivity
  have hwu : (w : ℝ) * (1 / 2 : ℝ) ^ V w ≤ 1 := by
    have h6 : (1 / 2 : ℝ) ^ V w ≤ (1 / 2 : ℝ) ^ w := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := F.hV w; omega)
    have h7 : (w : ℝ) * (1 / 2 : ℝ) ^ w ≤ 1 := by
      have : (w : ℝ) ≤ 2 ^ w := by exact_mod_cast Nat.lt_two_pow_self.le
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact this
    nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  unfold famShift
  constructor
  · linarith
  · nlinarith

/-- The shift is polynomially bounded. -/
theorem CoreFam.shift_pb (F : CoreFam V X B x b) : PB fun w => (famShift V X B w : ℝ) := by
  refine (PB.natCast.add (PB.const 2)).of_eventually_le ?_
  filter_upwards [F.shift] with w hw
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  linarith [hw.2, (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

/-! ### The main term -/

theorem arctan_sub_le {s t : ℝ} (h : s ≤ t) : Real.arctan t - Real.arctan s ≤ t - s := by
  have hm : Monotone fun r : ℝ => r - Real.arctan r := by
    refine monotone_of_deriv_nonneg ?_ fun r => ?_
    · exact differentiable_id.sub Real.differentiable_arctan
    · have hd : HasDerivAt (fun r : ℝ => r - Real.arctan r) (1 - 1 / (1 + r ^ 2)) r :=
        (hasDerivAt_id r).sub (Real.hasDerivAt_arctan r)
      rw [hd.deriv, sub_nonneg, div_le_one (by positivity)]
      nlinarith [sq_nonneg r]
  have := hm h
  simp only at this
  linarith

theorem abs_arctan_le_two (t : ℝ) : |Real.arctan t| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [Real.arctan_lt_pi_div_two t, Real.neg_pi_div_two_lt_arctan t, Real.pi_lt_four]

/-- The real part of the main term at `t + ib`. -/
noncomputable def mainRe (t b : ℝ) : ℝ :=
  (t - 1 / 2) * (Real.log (t * t + b * b) / 2) - b * Real.arctan (b / t) - t + Real.log (2 * Real.pi) / 2

/-- The imaginary part of the main term at `t + ib`. -/
noncomputable def mainIm (t b : ℝ) : ℝ :=
  (t - 1 / 2) * Real.arctan (b / t) + b * (Real.log (t * t + b * b) / 2) - b + 0

theorem stirlingMain_parts {t b : ℝ} (ht : 0 < t) :
    (CGamma.stirlingMain ⟨t, b⟩).re = mainRe t b ∧ (CGamma.stirlingMain ⟨t, b⟩).im = mainIm t b := by
  have hl1 : (Complex.log ⟨t, b⟩).re = Real.log (t * t + b * b) / 2 := by
    rw [Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), Complex.normSq_mk]
  have hl2 : (Complex.log ⟨t, b⟩).im = Real.arctan (b / t) := by
    rw [Complex.log_im, arg_of_re_pos (by simpa using ht)]
  unfold CGamma.stirlingMain mainRe mainIm
  constructor
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.ofReal_re, hl1, hl2, Complex.one_re,
      Complex.div_ofNat_re, Complex.one_im, Complex.div_ofNat_im]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.sub_re, Complex.ofReal_im, hl1, hl2, Complex.one_re,
      Complex.div_ofNat_re, Complex.one_im, Complex.div_ofNat_im]
    ring

theorem abs_log_le {n c : ℝ} (hc : 0 < c) (hn : c ≤ n) : |Real.log n| ≤ n + |Real.log c| := by
  have hn0 : 0 < n := lt_of_lt_of_le hc hn
  rw [abs_le]
  constructor
  · have := Real.log_le_log hc hn
    linarith [neg_abs_le (Real.log c)]
  · linarith [Real.log_le_sub_one_of_pos hn0, abs_nonneg (Real.log c)]

theorem aw_halfLnTwoPi (hV : ∀ w, w + 64 ≤ V w) (hVpb : PB fun w => (V w : ℝ)) :
    AW (fun w => halfLnTwoPi (V w)) fun _ => Real.log (2 * Real.pi) / 2 := by
  have h1 : LW (fun w => Encl.mul (V w) (Encl.nat 2) (Encl.pi (V w))) fun _ => ((2 : ℕ) : ℝ) * Real.pi :=
    LW.mul hV (LW.nat (n := fun _ => 2) fun _ => by norm_num) (LW.pi hV)
  have h2 := (LW.ln hV hVpb h1 (G := fun _ => |Real.log (((2 : ℕ) : ℝ) * Real.pi)|) (PB.const _) fun _ => le_rfl).half
  simpa [halfLnTwoPi] using h2

/-- **The main term**: its enclosure is found from some `w` on, with a geometrically small width. -/
theorem CoreFam.main (F : CoreFam V X B x b) :
    ∃ (S : ℕ → CEncl) (ε : ℕ → ℝ), GS ε ∧ PB (fun w => ‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ))‖) ∧
      ∀ᶠ w in atTop, cgamMain (V w) (cgamY (V w) (X w) (B w) (famShift V X B w)) = some (S w) ∧
        CW (S w) (CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ))) (ε w) := by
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
  have hYL := hY.toLW ht1
  have hlre := (LW.ln hV F.hVpb hNL (G := fun w => n w + |Real.log (b * b)|) (hN.1.add (PB.const _)) fun w =>
    abs_log_le (mul_pos hb hb) (by nlinarith [mul_self_nonneg (t w)])).half
  have hq := AW.divPos hV hB hY ht1
  have hlim := AW.mono hV hq roundsOn_atan Real.arctan_strictMono.monotone (K := 1) (Bf := 2)
    (fun s r h => by simpa using arctan_sub_le h) zero_le_one abs_arctan_le_two
  have hA : AW (fun w => Encl.sub (V w) (Encl.add (V w) (X w) (Encl.nat (famShift V X B w))) (ptEncl halfF)) fun w => t w - 1 / 2 :=
    AW.sub hV hY (AW.exact toVal_halfF)
  have R1 := AW.add hV (AW.sub hV (AW.sub hV (AW.mulAny hV hA hlre) (AW.mulAny hV hB hlim)) hY) (aw_halfLnTwoPi hV F.hVpb)
  have R2 := AW.add hV (AW.sub hV (AW.add hV (AW.mulAny hV hA hlim) (AW.mulAny hV hB hlre)) hB)
    (AW.exact (t := zero) toVal_zero_real)
  obtain ⟨pb1, ε1, g1, e1⟩ := R1
  obtain ⟨pb2, ε2, g2, e2⟩ := R2
  obtain ⟨l1, gl1, el1⟩ := hNL
  obtain ⟨l2, gl2, el2⟩ := hYL
  have hz : ∀ w, ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)) = ⟨t w, b⟩ := fun w => by
    apply Complex.ext <;> simp [ht]
  refine ⟨fun w => cAdd (V w) (cSub (V w) (cMul (V w)
      (Encl.sub (V w) (cgamY (V w) (X w) (B w) (famShift V X B w)).1 (ptEncl halfF), (cgamY (V w) (X w) (B w) (famShift V X B w)).2)
      (Encl.half (lnOfEncl (cNorm (V w) (cgamY (V w) (X w) (B w) (famShift V X B w))) (V w)),
        monoEncl atanPrecRound (Encl.divPos (V w) (cgamY (V w) (X w) (B w) (famShift V X B w)).2
          (cgamY (V w) (X w) (B w) (famShift V X B w)).1) (V w)))
      (cgamY (V w) (X w) (B w) (famShift V X B w))) (halfLnTwoPi (V w), ptEncl zero),
    fun w => ε1 w + ε2 w, g1.add g2, ?_, ?_⟩
  · refine (pb1.abs.add pb2.abs).of_eventually_le ?_
    filter_upwards [ht1] with w h1
    obtain ⟨p1, p2⟩ := stirlingMain_parts (t := t w) (b := b) (by linarith)
    rw [hz w, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    rw [p1, p2]
    rfl
  · filter_upwards [ht1, e1, e2, el1, el2] with w h1 k1 k2 k3 k4
    obtain ⟨p1, p2⟩ := stirlingMain_parts (t := t w) (b := b) (by linarith)
    have c1 : lt zero (cgamY (V w) (X w) (B w) (famShift V X B w)).1.1 = true := by
      obtain ⟨l, h, hl, hh, h0, -, -, -⟩ := k4.2
      exact (lt_eq_true_iff toVal_zero_real hl).mpr h0
    have c2 : lt zero (cNorm (V w) (cgamY (V w) (X w) (B w) (famShift V X B w))).1 = true := by
      obtain ⟨l, h, hl, hh, h0, -, -, -⟩ := k3.2
      exact (lt_eq_true_iff toVal_zero_real hl).mpr h0
    refine ⟨?_, ?_, ?_⟩
    · unfold cgamMain
      rw [ite_eq_left (by rw [c1, c2]; rfl)]
    · rw [hz w, p1]
      exact k1.mono (by linarith [k2.width_nonneg])
    · rw [hz w, p2]
      exact k2.mono (by linarith [k1.width_nonneg])

/-! ### The bound of `U` -/

/-- **`U ≤ 11/10`** when the real part is at least `20` times the imaginary part and the enclosures are relatively narrow. -/
theorem cgamU_le {W : ℕ} (hW : 64 ≤ W) {y : CEncl} {yv : ℂ} {lam : ℝ} (hn : LEncl (cNorm W y) (Complex.normSq yv) lam)
    (hre : LEncl y.1 yv.re lam) (hl0 : 0 ≤ lam) (hl : lam ≤ 1 / 1000) (him : 0 ≤ yv.im) (h20 : 20 * yv.im ≤ yv.re) (v : ℝ)
    (hv : (cgamU W y).toVal = some (v : EReal)) : v ≤ 11 / 10 := by
  have : NeZero W := ⟨by omega⟩
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
  have hu := half_pow_le_4096 hW
  have hu8 : (1 / 2 : ℝ) ^ W ≤ 1 / 8 := by linarith
  have hs : LEncl (Encl.sqrt W (cNorm W y)) ‖yv‖ (lam + 6 * (1 / 2 : ℝ) ^ W) := by
    have := lencl_sqrt hu8 (lo := (cNorm W y).1) (hi := (cNorm W y).2) hn
    rw [Complex.norm_def]
    exact this.mono (by linarith)
  have hre' := hre.mono (by linarith : lam ≤ lam + 6 * (1 / 2 : ℝ) ^ W)
  have hdiv := LEncl.div hu8 (LEncl.add' hu8 hs hs) (LEncl.add' hu8 hs hre')
  obtain ⟨l, h, hl', hh, h0, h1, h2, h3⟩ := hdiv
  have hvh : v = h := by
    have : (cgamU W y).toVal = some (h : EReal) := hh
    rw [hv, Option.some.injEq, EReal.coe_eq_coe_iff] at this
    exact this
  have hre0 : 0 < yv.re := hre.pos
  have hnorm : ‖yv‖ ≤ 21 / 20 * yv.re := by
    have := Complex.norm_le_abs_re_add_abs_im yv
    rw [abs_of_pos hre0, abs_of_nonneg him] at this
    linarith
  have hn0 : 0 ≤ ‖yv‖ := norm_nonneg yv
  have hval : (‖yv‖ + ‖yv‖) / (‖yv‖ + yv.re) ≤ 103 / 100 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set Λ := lam + 6 * (1 / 2 : ℝ) ^ W + 6 * (1 / 2 : ℝ) ^ W + (lam + 6 * (1 / 2 : ℝ) ^ W + 6 * (1 / 2 : ℝ) ^ W) + 6 * (1 / 2 : ℝ) ^ W
    with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛ1 : Λ ≤ 1 / 100 := by rw [hΛ]; linarith
  have he := exp_le_one_add_two_mul hΛ0 (by linarith)
  rw [hvh]
  have hl103 : l ≤ 103 / 100 := h1.trans hval
  nlinarith

/-- The enclosures of `|y|²` and of `Re y` are relatively narrow. -/
theorem CoreFam.lw (F : CoreFam V X B x b) :
    ∃ lam : ℕ → ℝ, GS lam ∧ ∀ᶠ w in atTop, 0 ≤ lam w ∧
      LEncl (cNorm (V w) (cgamY (V w) (X w) (B w) (famShift V X B w)))
        (Complex.normSq ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ))) (lam w) ∧
      LEncl (cgamY (V w) (X w) (B w) (famShift V X B w)).1 ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)).re (lam w) := by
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
  obtain ⟨l1, gl1, el1⟩ := hN.toLW hn1
  obtain ⟨l2, gl2, el2⟩ := hY.toLW ht1
  refine ⟨fun w => l1 w + l2 w, gl1.add gl2, ?_⟩
  filter_upwards [el1, el2] with w k1 k2
  have e1 : Complex.normSq ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)) = n w := by
    rw [Complex.normSq_apply]; simp [hn, ht]
  have e2 : ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)).re = t w := by simp [ht]
  rw [e1, e2]
  exact ⟨by linarith [k1.1, k2.1], k1.2.mono (by linarith [k2.1]), k2.2.mono (by linarith [k1.1])⟩

/-! ### Sequences -/

/-- `a^(w/2+6) 2^(−V w)` is geometrically small for `a < 4`. -/
theorem gs_pow_half (hV : ∀ w, w + 64 ≤ V w) {a : ℝ} (ha1 : 1 ≤ a) (ha4 : a < 4) :
    GS fun w => a ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ V w := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hg := (GS.geom (r := a / 4) (by positivity) (by linarith) (c := 3) (by norm_num) (e := fun w => w / 2)
    (by filter_upwards [eventually_ge_atTop 2] with w hw; omega)).const_mul (a ^ 6)
  refine hg.of_le (Eventually.of_forall fun w => ?_)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h1 : (1 / 2 : ℝ) ^ V w ≤ (1 / 2 : ℝ) ^ (2 * (w / 2)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hV w; omega)
  have h2 : (1 / 2 : ℝ) ^ (2 * (w / 2)) = (1 / 4 : ℝ) ^ (w / 2) := by rw [pow_mul]; norm_num
  have h3 : a ^ (w / 2 + 6) * (1 / 4 : ℝ) ^ (w / 2) = a ^ 6 * (a / 4) ^ (w / 2) := by
    rw [show a / 4 = a * (1 / 4) by ring, mul_pow]; ring
  calc a ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ V w ≤ a ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ (2 * (w / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = a ^ 6 * (a / 4) ^ (w / 2) := by rw [h2, h3]

theorem serT_eq (W M : ℕ) (K : ℝ) :
    serT W M (muR1 W (K * (1 / 2 : ℝ) ^ W)) (muR2 W (K * (1 / 2 : ℝ) ^ W))
      = 3 ^ M * ((11 * (38 * K + 138) + 384) * (1 / 2 : ℝ) ^ W) := by
  unfold serT serC muR2 muR1
  ring

/-- The bound of the remainder at the end of the table. -/
theorem muRho_le {W M n : ℕ} {r c : ℝ} (hW : 64 ≤ W) (hM1 : 1 ≤ M) (hMn : M ≤ n)
    (hη0 : 0 ≤ serEta W M (muR1 W r) (muR2 W r))
    (hη : serEta W M (muR1 W r) (muR2 W r) ≤ 2 * c * (3 ^ n * (1 / 2 : ℝ) ^ W) + 40 * (1 / 2 : ℝ) ^ W) :
    muRho W M r ≤ 5 * (9 / 10 : ℝ) ^ M + 8 * (2 * c + 40) * ((18 / 5 : ℝ) ^ n * (1 / 2 : ℝ) ^ W) := by
  set u := (1 / 2 : ℝ) ^ W with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 := half_pow_le_4096 hW
  set A := 11 / 10 * (1 + 2 * u) with hA
  have hA0 : 0 ≤ A := by positivity
  have hA65 : A ≤ 6 / 5 := by rw [hA]; linarith
  have hA81 : A * (81 / 100) ≤ 9 / 10 := by rw [hA]; linarith
  have e1 : (9 / 10 : ℝ) ^ (2 * M - 1) = (81 / 100 : ℝ) ^ M * (10 / 9) := by
    have h : (9 / 10 : ℝ) ^ (2 * M - 1) * (9 / 10) = (81 / 100 : ℝ) ^ M := by
      rw [← pow_succ, show 2 * M - 1 + 1 = 2 * M by omega, pow_mul]; norm_num
    rw [← h]; ring
  have p1 : A ^ M * (81 / 100 : ℝ) ^ M ≤ (9 / 10 : ℝ) ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hA81 M
  have p2 : A ^ M ≤ (6 / 5 : ℝ) ^ n :=
    (pow_le_pow_left₀ hA0 hA65 M).trans (pow_le_pow_right₀ (by norm_num) hMn)
  have p3 : (6 / 5 : ℝ) ^ n * 3 ^ n = (18 / 5 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have p4 : (6 / 5 : ℝ) ^ n ≤ (18 / 5 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  set η := serEta W M (muR1 W r) (muR2 W r) with hηd
  set G := (18 / 5 : ℝ) ^ n * u with hG
  have hG0 : 0 ≤ G := by positivity
  have hAM0 : 0 ≤ A ^ M := by positivity
  have q1 : A ^ M * η ≤ (2 * c + 40) * G := by
    have k1 : A ^ M * η ≤ (6 / 5 : ℝ) ^ n * η := mul_le_mul_of_nonneg_right p2 hη0
    have k2 : (6 / 5 : ℝ) ^ n * η ≤ (6 / 5 : ℝ) ^ n * (2 * c * (3 ^ n * u) + 40 * u) :=
      mul_le_mul_of_nonneg_left hη (by positivity)
    have k3 : (6 / 5 : ℝ) ^ n * (2 * c * (3 ^ n * u) + 40 * u) = 2 * c * ((6 / 5 : ℝ) ^ n * 3 ^ n * u) + 40 * ((6 / 5 : ℝ) ^ n * u) := by
      ring
    have k4 : (6 / 5 : ℝ) ^ n * u ≤ G := mul_le_mul_of_nonneg_right p4 hu0
    rw [p3] at k3
    nlinarith
  have q0 : 0 ≤ A ^ M * η := mul_nonneg hAM0 hη0
  have hpow0 : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ M := by positivity
  have hmain : muRho W M r = (4 * (10 / 9) * (A ^ M * (81 / 100 : ℝ) ^ M) + 4 * (A ^ M * η)) * (1 + 2 * u) := by
    unfold muRho
    rw [e1]
    ring
  rw [hmain]
  have hAp0 : 0 ≤ A ^ M * (81 / 100 : ℝ) ^ M := by positivity
  nlinarith [mul_nonneg hAp0 hu0, mul_nonneg q0 hu0, mul_nonneg hpow0 hu0, mul_nonneg hG0 hu0]

/-- The number of terms tends to infinity, and it is between `6` and `w/2 + 6`. -/
theorem CoreFam.terms (F : CoreFam V X B x b) :
    Tendsto (fun w => cgamTermCount w (X w) (B w)) atTop atTop ∧
      ∀ w, 6 ≤ cgamTermCount w (X w) (B w) ∧ cgamTermCount w (X w) (B w) ≤ w / 2 + 6 := by
  obtain ⟨e₀, hE⟩ := F.exp_bound
  refine ⟨tendsto_atTop.mpr fun K' => ?_, fun w => ?_⟩
  · obtain ⟨W, hW⟩ := lnGammaTerms_tendsto e₀ K'
    filter_upwards [hE, eventually_ge_atTop W] with w h1 h2
    have h3 : (w / 4).log2 ≤ w.log2 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (Nat.div_le_self w 4)
    have := hW w h2 (max (lnGammaShiftExp w + 1) (posExpNat (max (expOf (X w).2) (expOf (B w).2))) - 1) (by
      unfold lnGammaShiftExp
      omega)
    unfold cgamTermCount
    omega
  · obtain ⟨h1, h2, -⟩ := lnGammaTerms_bounds w (max (lnGammaShiftExp w + 1) (posExpNat (max (expOf (X w).2) (expOf (B w).2))) - 1)
    unfold cgamTermCount
    omega

theorem tendsto_zero_congr {f g : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) (ha : a = 0) (he : ∀ w, g w = f w) :
    Tendsto g atTop (𝓝 0) := by
  subst ha
  exact h.congr fun w => (he w).symm

/-! ### The core -/

set_option maxHeartbeats 1600000 in
/-- **The hypotheses of the core hold from some `w` on**: the factors have geometrically small relative widths, the series satisfies
`MuHyp`, the main term is enclosed, and the width `εe` of the sum of the two tends to `0`; `G` bounds the relative widths of the rising
products. -/
theorem CoreFam.pre (F : CoreFam V X B x b) :
    ∃ (K : ℝ) (S : ℕ → CEncl) (εS εe ρb G : ℕ → ℝ), 0 ≤ K ∧ Tendsto εe atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      IsEncl (X w) x ∧ lt zero (X w).1 = true ∧
      (∀ j : ℕ, RC (cgamY (V w) (X w) (B w) j) ((⟨x, b⟩ : ℂ) + j) (K * (1 / 2 : ℝ) ^ V w)) ∧
      MuHyp (V w) w (cgamTermCount w (X w) (B w)) (cgamY (V w) (X w) (B w) (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w)))
        ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ)) (K * (1 / 2 : ℝ) ^ V w) (ρb w) ∧
      cgamMain (V w) (cgamY (V w) (X w) (B w) (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w))) = some (S w) ∧
      CW (S w) (CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ))) (εS w) ∧
      εS w + muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w)
        + 4 * (‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ))‖ + 21 / 10 + εS w
          + muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w)) * (1 / 2 : ℝ) ^ V w ≤ εe w ∧
      K * (1 / 2 : ℝ) ^ V w ≤ 1 / 4 ∧
      3 ^ cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) * (K * (1 / 2 : ℝ) ^ V w + 64 * (1 / 2 : ℝ) ^ V w) ≤ G w := by
  have hV := F.hV
  have hx := F.hx
  have hb := F.hb
  obtain ⟨Cx, hCx, hX⟩ := F.hX
  obtain ⟨Cb, hCb, hB⟩ := F.hB
  obtain ⟨S, εS, gS, pbS, hS⟩ := F.main
  obtain ⟨lam, glam, hlam⟩ := F.lw
  obtain ⟨hMinf, hMb⟩ := F.terms
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (5 * Cx + Cb) / b + 4 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨c₃, hc₃⟩ : ∃ c : ℝ, c = 11 * (38 * K + 138) + 384 := ⟨_, rfl⟩
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun w => (1 / 2 : ℝ) ^ V w := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G : ℕ → ℝ, G = fun w => (3 : ℝ) ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ V w := ⟨_, rfl⟩
  obtain ⟨G4, hG4⟩ : ∃ G : ℕ → ℝ, G = fun w => (18 / 5 : ℝ) ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ V w := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, M = fun w => cgamTermCount w (X w) (B w) := ⟨_, rfl⟩
  obtain ⟨Nm, hNm⟩ : ∃ N : ℕ → ℝ, N = fun w => ‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ))‖ := ⟨_, rfl⟩
  obtain ⟨ηb, hηb⟩ : ∃ η : ℕ → ℝ, η = fun w : ℕ => 2 * (c₃ * G3 w) + 40 * u w + 4 * ((w : ℝ) + 8) * u w := ⟨_, rfl⟩
  obtain ⟨ρb, hρb⟩ : ∃ ρ : ℕ → ℝ, ρ = fun w => (1 / 2 : ℝ) ^ (w + 16) + (5 * (9 / 10 : ℝ) ^ M w + 8 * (2 * c₃ + 40) * G4 w) :=
    ⟨_, rfl⟩
  obtain ⟨σb, hσb⟩ : ∃ σ : ℕ → ℝ, σ = fun w : ℕ => ((w : ℝ) + 6) * ηb w + 2 * ρb w + 4 * ((w : ℝ) + 8 + ρb w) * u w := ⟨_, rfl⟩
  obtain ⟨εe, hεe⟩ : ∃ ε : ℕ → ℝ, ε = fun w => εS w + σb w + 4 * (Nm w + 21 / 10 + εS w + σb w) * u w := ⟨_, rfl⟩
  -- the limits
  have gu : GS u := by rw [hu]; exact GS.half_pow hV
  have gG3 : GS G3 := by rw [hG3]; exact gs_pow_half hV (by norm_num) (by norm_num)
  have gG4 : GS G4 := by rw [hG4]; exact gs_pow_half hV (by norm_num) (by norm_num)
  have pw : PB fun w : ℕ => (w : ℝ) := PB.natCast
  have gη : GS ηb := by
    rw [hηb]
    exact (((gG3.const_mul c₃).const_mul 2).add (gu.const_mul 40)).add (GS.pb_mul ((pw.add (PB.const 8)).const_mul 4) gu)
  have tu := gu.tendsto
  have tρ : Tendsto ρb atTop (𝓝 0) := by
    have t1 : Tendsto (fun w : ℕ => (1 / 2 : ℝ) ^ (w + 16)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 16)
    have t2 : Tendsto (fun w => (9 / 10 : ℝ) ^ M w) atTop (𝓝 0) := by
      rw [hM]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hMinf
    refine tendsto_zero_congr (t1.add ((t2.const_mul 5).add (gG4.const_mul (8 * (2 * c₃ + 40))).tendsto)) (by norm_num) fun w => ?_
    rw [hρb]
  have tσ : Tendsto σb atTop (𝓝 0) := by
    have t1 := (GS.pb_mul (pw.add (PB.const 6)) gη).tendsto
    have t2 := (GS.pb_mul ((pw.add (PB.const 8)).const_mul 4) gu).tendsto
    have t3 := (tρ.const_mul 4).mul tu
    refine tendsto_zero_congr ((t1.add (tρ.const_mul 2)).add (t2.add t3)) (by norm_num) fun w => ?_
    rw [hσb]
    ring
  have tε : Tendsto εe atTop (𝓝 0) := by
    have t1 := (GS.pb_mul (pbS.const_mul 4) gu).tendsto
    have t2 := (gu.const_mul (4 * (21 / 10))).tendsto
    have t3 := (gS.tendsto.const_mul 4).mul tu
    have t4 := (tσ.const_mul 4).mul tu
    refine tendsto_zero_congr (((gS.tendsto.add tσ).add (t1.add t2)).add (t3.add t4)) (by norm_num) fun w => ?_
    rw [hεe, hNm]
    ring
  -- the conditions that hold from some `w` on
  have hev1 := (gu.const_mul Cx).eventually_le (half_pos hx)
  have hev2 := (gu.const_mul (38 * K + 138)).eventually_le (by norm_num : (0 : ℝ) < 1 / 40)
  have hev3 := (gG3.const_mul c₃).eventually_le (by norm_num : (0 : ℝ) < 1 / 8)
  have hev4 := (GS.pb_mul (pw.add (PB.const 6)) gη).eventually_le one_pos
  have hev8 := (gu.const_mul K).eventually_le (by norm_num : (0 : ℝ) < 1 / 4)
  have hev10 := glam.eventually_le (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (20 * b + 1))
  refine ⟨K, S, εS, εe, ρb, fun w => (K + 64) * G3 w, hK0, tε, (gG3.const_mul (K + 64)).tendsto, ?_⟩
  filter_upwards [hX, hB, hS, hlam, F.shift, hev1, hev2, hev3, hev4, hev8, hev10, eventually_ge_atTop N,
    eventually_ge_atTop 40] with w aX aB aS aL aSh e1 e2 e3 e4 e8 e10 eN e40
  have hV64 : 64 ≤ V w := by have := hV w; omega
  have huw : u w = (1 / 2 : ℝ) ^ V w := by rw [hu]
  have hG3w : G3 w = (3 : ℝ) ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ V w := by rw [hG3]
  have hG4w : G4 w = (18 / 5 : ℝ) ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ V w := by rw [hG4]
  have hMw' : M w = cgamTermCount w (X w) (B w) := by rw [hM]
  have hηw : ηb w = 2 * (c₃ * G3 w) + 40 * (1 / 2 : ℝ) ^ V w + 4 * ((w : ℝ) + 8) * (1 / 2 : ℝ) ^ V w := by rw [hηb, hu]
  have hρw : ρb w = (1 / 2 : ℝ) ^ (w + 16) + (5 * (9 / 10 : ℝ) ^ M w + 8 * (2 * c₃ + 40) * G4 w) := by rw [hρb]
  have hσw : σb w = ((w : ℝ) + 6) * ηb w + 2 * ρb w + 4 * ((w : ℝ) + 8 + ρb w) * (1 / 2 : ℝ) ^ V w := by rw [hσb, hu]
  have hεw : εe w = εS w + σb w + 4 * (Nm w + 21 / 10 + εS w + σb w) * (1 / 2 : ℝ) ^ V w := by rw [hεe, hu]
  have hNw : Nm w = ‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ))‖ := by rw [hNm]
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V w := by positivity
  have hu1 : (1 / 2 : ℝ) ^ V w ≤ 1 / 4096 := half_pow_le_4096 hV64
  simp only [hu] at e1 e2 e8
  have hG30 : 0 ≤ G3 w := by rw [hG3w]; positivity
  have hG40 : 0 ≤ G4 w := by rw [hG4w]; positivity
  obtain ⟨hM6, hMle⟩ := hMb w
  rw [← hMw'] at hM6 hMle
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hwN : (N : ℝ) ≤ w := by exact_mod_cast eN
  have hw40 : (40 : ℝ) ≤ w := by exact_mod_cast e40
  have hMr : (M w : ℝ) ≤ (w : ℝ) / 2 + 6 := by
    have h1 : (M w : ℝ) ≤ ((w / 2 + 6 : ℕ) : ℝ) := by exact_mod_cast hMle
    push_cast at h1
    linarith [(Nat.cast_div_le : ((w / 2 : ℕ) : ℝ) ≤ (w : ℝ) / 2)]
  have hM0 : (0 : ℝ) ≤ M w := Nat.cast_nonneg _
  have hxl : lt zero (X w).1 = true := by
    obtain ⟨l, h, hl, hh, k1, k2, k3⟩ := aX
    have := (le_abs_self _).trans e1
    exact (lt_eq_true_iff toVal_zero_real hl).mpr (by linarith)
  have hf : ∀ j : ℕ, RC (cgamY (V w) (X w) (B w) j) ((⟨x, b⟩ : ℂ) + j) (K * (1 / 2 : ℝ) ^ V w) := fun j => by
    rw [hK]
    exact factor_rc hV64 aX aB hb hCx hCb j
  have hre : ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)).re = x + (famShift V X B w : ℝ) := by simp
  have him : ((⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)).im = b := by simp
  have hnorm : x + (famShift V X B w : ℝ) ≤ ‖(⟨x, b⟩ : ℂ) + (famShift V X B w : ℕ)‖ := by
    rw [← hre]; exact Complex.re_le_norm _
  have h3M : (3 : ℝ) ^ M w ≤ 3 ^ (w / 2 + 6) := pow_le_pow_right₀ (by norm_num) hMle
  have hT : serT (V w) (M w) (muR1 (V w) (K * (1 / 2 : ℝ) ^ V w)) (muR2 (V w) (K * (1 / 2 : ℝ) ^ V w)) ≤ c₃ * G3 w := by
    rw [serT_eq, ← hc₃, hG3w]
    calc (3 : ℝ) ^ M w * (c₃ * (1 / 2 : ℝ) ^ V w) ≤ 3 ^ (w / 2 + 6) * (c₃ * (1 / 2 : ℝ) ^ V w) :=
          mul_le_mul_of_nonneg_right h3M (by positivity)
      _ = c₃ * (3 ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ V w) := by ring
  have hT0 : 0 ≤ serT (V w) (M w) (muR1 (V w) (K * (1 / 2 : ℝ) ^ V w)) (muR2 (V w) (K * (1 / 2 : ℝ) ^ V w)) := by
    rw [serT_eq, ← hc₃]; positivity
  have hη0 : 0 ≤ serEta (V w) (M w) (muR1 (V w) (K * (1 / 2 : ℝ) ^ V w)) (muR2 (V w) (K * (1 / 2 : ℝ) ^ V w)) := by
    unfold serEta; positivity
  have hη : serEta (V w) (M w) (muR1 (V w) (K * (1 / 2 : ℝ) ^ V w)) (muR2 (V w) (K * (1 / 2 : ℝ) ^ V w))
      ≤ 2 * (c₃ * G3 w) + 40 * (1 / 2 : ℝ) ^ V w := by
    unfold serEta; linarith
  have hη'0 : 0 ≤ serEta' (V w) (M w) (muR1 (V w) (K * (1 / 2 : ℝ) ^ V w)) (muR2 (V w) (K * (1 / 2 : ℝ) ^ V w)) := by
    unfold serEta'; positivity
  have hη' : serEta' (V w) (M w) (muR1 (V w) (K * (1 / 2 : ℝ) ^ V w)) (muR2 (V w) (K * (1 / 2 : ℝ) ^ V w)) ≤ ηb w := by
    unfold serEta'
    rw [hηw]
    have h4 : 4 * ((M w : ℝ) + 2) * (1 / 2 : ℝ) ^ V w ≤ 4 * ((w : ℝ) + 8) * (1 / 2 : ℝ) ^ V w :=
      mul_le_mul_of_nonneg_right (by linarith) hu0
    linarith
  have hMη : (M w : ℝ) * serEta' (V w) (M w) (muR1 (V w) (K * (1 / 2 : ℝ) ^ V w)) (muR2 (V w) (K * (1 / 2 : ℝ) ^ V w))
      ≤ ((w : ℝ) + 6) * ηb w := mul_le_mul (by linarith) hη' hη'0 (by linarith)
  have hρ2 := muRho_le (W := V w) (M := M w) (n := w / 2 + 6) (r := K * (1 / 2 : ℝ) ^ V w) (c := c₃) hV64 (by omega) hMle hη0
    (by rw [hG3w] at hη; linarith)
  have hρ0 : 0 ≤ 5 * (9 / 10 : ℝ) ^ M w + 8 * (2 * c₃ + 40) * G4 w := by positivity
  have hρ1 : (2 : ℝ) ^ (-((w + 16 : ℕ) : ℤ)) ≤ ρb w := by
    have : (2 : ℝ) ^ (-((w + 16 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (w + 16) := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [this, hρw]
    linarith
  have hρpos : 0 ≤ ρb w := by rw [hρw]; positivity
  have Hμ : MuHyp (V w) w (cgamTermCount w (X w) (B w)) (cgamY (V w) (X w) (B w) (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w)))
      ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ)) (K * (1 / 2 : ℝ) ^ V w) (ρb w) := by
    rw [← hMw']
    exact
    { hV := hV64
      hy := hf _
      hr0 := by positivity
      hr := by
        have := (le_abs_self _).trans e2
        unfold muR1
        linarith
      hre := by
        have := aSh.1
        unfold famShift at hre him this
        rw [hre, him]
        linarith
      him := by unfold famShift at him; rw [him]; exact hb.le
      hM1 := by omega
      hM := by
        have := aSh.1
        unfold famShift at hnorm this
        linarith
      hU := cgamU_le hV64 aL.2.1 aL.2.2 aL.1 ((le_abs_self _).trans e10) (by rw [him]; exact hb.le)
        (by have := aSh.1; rw [hre, him]; linarith)
      hT := hT.trans ((le_abs_self _).trans e3)
      hE := hMη.trans ((le_abs_self _).trans e4)
      hρ1 := hρ1
      hρ2 := by rw [hρw, hG4w]; have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (w + 16) := by positivity
                linarith }
  have hσ : muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w) ≤ σb w := by
    unfold muSigma
    rw [← hMw', hσw]
    have h4 : 4 * ((M w : ℝ) + 2 + ρb w) * (1 / 2 : ℝ) ^ V w ≤ 4 * ((w : ℝ) + 8 + ρb w) * (1 / 2 : ℝ) ^ V w :=
      mul_le_mul_of_nonneg_right (by linarith) hu0
    linarith
  have hεle : εS w + muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w)
      + 4 * (‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ))‖ + 21 / 10 + εS w
        + muSigma (V w) (cgamTermCount w (X w) (B w)) (K * (1 / 2 : ℝ) ^ V w) (ρb w)) * (1 / 2 : ℝ) ^ V w ≤ εe w := by
    have hN' : ‖CGamma.stirlingMain ((⟨x, b⟩ : ℂ) + (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℕ))‖ = Nm w := by
      rw [hNw]; rfl
    rw [hN', hεw]
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ) hu0]
  have hδle : cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) ≤ w / 2 + 6 := by
    have h1 := aSh.2
    unfold famShift at h1
    have h2 : (2 * (cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) : ℝ)) ≤ ((w + 4 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : 2 * cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) ≤ w + 4 := by exact_mod_cast h2
    omega
  have h3δ : (3 : ℝ) ^ cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) ≤ 3 ^ (w / 2 + 6) :=
    pow_le_pow_right₀ (by norm_num) hδle
  have hPb : 3 ^ cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) * (K * (1 / 2 : ℝ) ^ V w + 64 * (1 / 2 : ℝ) ^ V w)
      ≤ (K + 64) * G3 w := by
    rw [hG3w]
    calc 3 ^ cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) * (K * (1 / 2 : ℝ) ^ V w + 64 * (1 / 2 : ℝ) ^ V w)
        ≤ 3 ^ (w / 2 + 6) * (K * (1 / 2 : ℝ) ^ V w + 64 * (1 / 2 : ℝ) ^ V w) := mul_le_mul_of_nonneg_right h3δ (by positivity)
      _ = (K + 64) * (3 ^ (w / 2 + 6) * (1 / 2 : ℝ) ^ V w) := by ring
  exact ⟨aX.isEncl, hxl, hf, Hμ, aS.1, aS.2, hεle, (le_abs_self _).trans e8, hPb⟩

/-- **The core converges**: from some `w` on the tests of `cgamCore` succeed, and the relative widths of `E` and of the rising product
`P` tend to `0`. -/
theorem CoreFam.core (F : CoreFam V X B x b) :
    ∃ (E : ℕ → CEncl) (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) ∧ (∀ w, 0 ≤ r w) ∧ ∀ᶠ w in atTop,
      cgamCore (V w) w (X w) (B w) = some (E w, cgamRising (V w) (X w) (B w) (famShift V X B w)) ∧
      RC (E w) (Complex.Gamma ⟨x, b⟩ * ∏ j ∈ range (famShift V X B w), ((⟨x, b⟩ : ℂ) + j)) (r w) ∧
      RC (cgamRising (V w) (X w) (B w) (famShift V X B w)) (∏ j ∈ range (famShift V X B w), ((⟨x, b⟩ : ℂ) + j)) (r w) := by
  have hV := F.hV
  obtain ⟨K, S, εS, εe, ρb, G, hK0, tε, tG, hpre⟩ := F.pre
  have gu := GS.half_pow hV
  have tu := gu.tendsto
  have tlam : Tendsto (fun w => expLam (V w) (εe w)) atTop (𝓝 0) := by
    have t1 := (GS.pb_mul ((F.hVpb.add (PB.const 9)).const_mul 80) gu).tendsto
    refine tendsto_zero_congr ((t1.add (tε.const_mul 24)).add (tu.div_const 4)) (by norm_num) fun w => ?_
    unfold expLam
    ring
  have ttrig : Tendsto (fun w => trigW (V w) (εe w)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun w => sinCosEpsW (V w + 12)) atTop (𝓝 0) :=
      tendsto_sinCosEpsW.comp (tendsto_atTop_mono (fun w => (by have := hV w; omega : w ≤ V w + 12)) tendsto_id)
    refine tendsto_zero_congr ((t1.add (tε.const_mul 4)).add (tu.const_mul 16)) (by norm_num) fun w => ?_
    unfold trigW
    ring
  have trE : Tendsto (fun w => 2 * trigW (V w) (εe w) + 2 * expLam (V w) (εe w) + 12 * (1 / 2 : ℝ) ^ V w) atTop (𝓝 0) :=
    tendsto_zero_congr (((ttrig.const_mul 2).add (tlam.const_mul 2)).add (tu.const_mul 12)) (by norm_num) fun w => rfl
  refine ⟨fun w => ((cgamCore (V w) w (X w) (B w)).getD ((ptEncl zero, ptEncl zero), (ptEncl zero, ptEncl zero))).1,
    fun w => |2 * trigW (V w) (εe w) + 2 * expLam (V w) (εe w) + 12 * (1 / 2 : ℝ) ^ V w| + |G w|, ?_, fun w => by positivity, ?_⟩
  · exact tendsto_zero_congr (trE.abs.add tG.abs) (by norm_num) fun w => rfl
  filter_upwards [hpre, tε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tlam.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), ttrig.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    tG.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with w hw e5 e6 e7 e9
  obtain ⟨aX, hxl, hf, Hμ, hS, hSw, hεle, hK4, hPb⟩ := hw
  obtain ⟨E, R, hcore, hE, hR0, hR, hP⟩ := cgamCore_at (εe := εe w) aX hxl hf Hμ hS hSw hεle e5 e6 e7 hK4 (hPb.trans e9)
  have hRP : R ≤ G w := by
    have h1 : (1 : ℝ) ≤ 3 ^ cgamShift (V w) (X w).1 (B w).1 (lnGammaShiftExp w) := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ K * (1 / 2 : ℝ) ^ V w + 64 * (1 / 2 : ℝ) ^ V w := by positivity
    nlinarith
  have hEeq : ((cgamCore (V w) w (X w) (B w)).getD ((ptEncl zero, ptEncl zero), (ptEncl zero, ptEncl zero))).1 = E := by
    rw [hcore]; rfl
  have n1 := le_abs_self (2 * trigW (V w) (εe w) + 2 * expLam (V w) (εe w) + 12 * (1 / 2 : ℝ) ^ V w)
  have n2 := abs_nonneg (2 * trigW (V w) (εe w) + 2 * expLam (V w) (εe w) + 12 * (1 / 2 : ℝ) ^ V w)
  have n3 := le_abs_self (G w)
  have n4 := abs_nonneg (G w)
  refine ⟨by rw [hcore]; rfl, ?_, ?_⟩
  · rw [hEeq]
    exact hE.mono (by linarith)
  · exact hP.mono (by linarith)

/-! ### The enclosure of `Γ` -/

/-- An enclosure of a width at most `ε` that contains `x`. -/
theorem AEncl.retarget {q : Encl} {t x ε : ℝ} (h : AEncl q t ε) (hx : IsEncl q x) : AEncl q x ε := by
  obtain ⟨l, u, hl, hu, -, -, h3⟩ := h
  obtain ⟨l', u', hl', hu', k1, k2⟩ := hx
  rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl'
  rw [hu, Option.some.injEq, EReal.coe_eq_coe_iff] at hu'
  subst hl' hu'
  exact ⟨l, u, hl, hu, k1, k2, h3⟩

theorem CW.retarget {q : CEncl} {t z : ℂ} {ε : ℝ} (h : CW q t ε) (hz : IsC q z) : CW q z ε :=
  ⟨h.1.retarget hz.1, h.2.retarget hz.2⟩

theorem prod_add_ne_zero {x b : ℝ} (hb : b ≠ 0) (δ : ℕ) : ∏ j ∈ range δ, ((⟨x, b⟩ : ℂ) + j) ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.im h
  simp at this
  exact hb this

theorem CoreFam.lt_zero_B (F : CoreFam V X B x b) : ∀ᶠ w in atTop, lt zero (B w).1 = true := by
  obtain ⟨l, g, e⟩ := F.awB.toLW_of_pos F.hb (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [e] with w k
  obtain ⟨lo, hi, hlo, -, h0, -, -, -⟩ := k.2
  exact (lt_eq_true_iff toVal_zero_real hlo).mpr h0

/-- **Without the reflection the enclosure of `Γ(x + ib)` converges.** -/
theorem CoreFam.box_direct (F : CoreFam V X B x b) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, ∀ (neg odd : Bool) (A A' : Encl),
      cgamBoxE (V w) w false (X w) (B w) neg odd A A' = some (Q w) ∧ CW (Q w) (Complex.Gamma ⟨x, b⟩) (ε w) := by
  obtain ⟨E, r, tr, hr0, hcore⟩ := F.core
  have gu := GS.half_pow F.hV
  refine ⟨fun w => cDiv (V w) (E w) (cgamRising (V w) (X w) (B w) (famShift V X B w)),
    fun w => (6 * r w + 76 * r w + 404 * (1 / 2 : ℝ) ^ V w) * ‖Complex.Gamma ⟨x, b⟩‖, ?_, ?_⟩
  · have := (((tr.const_mul 6).add (tr.const_mul 76)).add (gu.const_mul 404).tendsto).mul_const ‖Complex.Gamma ⟨x, b⟩‖
    simpa using this
  filter_upwards [hcore, F.lt_zero_B, tr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))] with w hc hB h64 neg odd A A'
  obtain ⟨c1, c2, c3⟩ := hc
  have hV64 : 64 ≤ V w := by have := F.hV w; omega
  have hP0 := prod_add_ne_zero (x := x) F.hb.ne' (famShift V X B w)
  obtain ⟨d1, d2⟩ := RC.div (by omega : V w ≠ 0) (by linarith [half_pow_le_4096 hV64]) c2 c3 hP0 (hr0 w) (by linarith) (hr0 w) h64
  rw [mul_div_cancel_right₀ _ hP0] at d2
  refine ⟨?_, d2⟩
  unfold cgamBoxE
  rw [ite_eq_left hB, ite_eq_right (by simp), c1]
  dsimp only
  rw [ite_eq_left d1]

/-! ### The sine of the reflection formula -/

theorem mulPos_lower_nonneg {W : ℕ} (hW : W ≠ 0) {a b : Encl} {al bl : ℝ} (ha : a.1.toVal = some (al : EReal))
    (hb : b.1.toVal = some (bl : EReal)) (h0 : 0 ≤ al) (h1 : 0 ≤ bl) :
    ∃ r : ℝ, (Encl.mulPos W a b).1.toVal = some (r : EReal) ∧ 0 ≤ r := by
  have : NeZero W := ⟨hW⟩
  have hc : lt a.1 zero = false := by
    rw [Bool.eq_false_iff, ne_eq, lt_eq_true_iff ha toVal_zero_real]
    exact not_lt.mpr h0
  obtain ⟨r, hr, r1, r2⟩ := mulFloor_abs ha hb W
  refine ⟨r, ?_, ?_⟩
  · unfold Encl.mulPos
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · have hu : (1 / 2 : ℝ) ^ W ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ W ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    rw [abs_of_nonneg (mul_nonneg h0 h1)] at r2
    nlinarith [mul_nonneg h0 h1]

theorem AEncl.to0 {a : Encl} {x ε : ℝ} (h : AEncl a x ε) (h0 : IsEncl0 a x) : AEncl0 a x ε := by
  obtain ⟨l, u, hl, hu, k1, k2, k3⟩ := h
  obtain ⟨l', u', hl', -, p0, -, -⟩ := h0
  rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl'
  subst hl'
  exact ⟨l, u, hl, hu, p0, k1, k2, k3⟩

theorem endsIn_icc {q : Encl} {x ε c : ℝ} (h : AEncl q x ε) (hp : IsEnclPos q x) (hc : x + ε ≤ c) :
    EndsIn q x (Set.Icc (0 : ℝ) c) := fun {l u} hl hu => by
  obtain ⟨l', u', hl', hu', k1, k2, k3⟩ := h
  rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl'
  rw [hu, Option.some.injEq, EReal.coe_eq_coe_iff] at hu'
  subst hl' hu'
  obtain ⟨l'', u'', hl'', -, p0, -, -⟩ := hp
  rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl''
  subst hl''
  exact ⟨⟨p0.le, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The widths of the sine and of the cosine by the rounded functions on `[0, 1]`. -/
theorem sinCos_unit_width {W : ℕ} (hW : W ≠ 0) {θ : Encl} {x ε : ℝ} (hθ : AEncl θ x ε) (h0 : le zero θ.1 = true)
    (h1 : le θ.2 one = true) :
    AEncl (monoEncl sinPrecRound θ W) (Real.sin x) (ε + 4 * (1 / 2 : ℝ) ^ W) ∧
      AEncl (antiEncl cosPrecRound θ W) (Real.cos x) (ε + 4 * (1 / 2 : ℝ) ^ W) := by
  have hS : EndsIn θ x (Set.Icc (0 : ℝ) 1) := endsIn_unit hθ.isEncl h0 h1
  have k1 := monoEncl_w (roundsOn_sin.mono (Set.subset_univ _)) (Real.strictMonoOn_sin.monotoneOn.mono icc_zero_one_subset_sin) hθ hS
    hW (K := 1) (Bf := 1) (fun a _ b _ hab => by
      have := abs_cosSin_sub_le true b a
      rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
      simpa [cosSin] using (le_abs_self _).trans this) zero_le_one fun a _ => Real.abs_sin_le_one a
  have k2 := antiEncl_w (roundsOn_cos.mono (Set.subset_univ _)) (Real.strictAntiOn_cos.antitoneOn.mono icc_zero_one_subset_cos) hθ hS
    hW (K := 1) (Bf := 1) (fun a _ b _ hab => by
      have := abs_cosSin_sub_le false a b
      rw [abs_sub_comm a b, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
      simpa [cosSin] using (le_abs_self _).trans this) zero_le_one fun a _ => Real.abs_cos_le_one a
  exact ⟨k1.mono (by linarith), k2.mono (by linarith)⟩

theorem exp_sub_le {s t c : ℝ} (hst : s ≤ t) (htc : t ≤ c) : Real.exp t - Real.exp s ≤ Real.exp c * (t - s) := by
  have h1 := Real.add_one_le_exp (-(t - s))
  have h2 : Real.exp s = Real.exp t * Real.exp (-(t - s)) := by rw [← Real.exp_add]; ring_nf
  have h3 := Real.exp_le_exp.mpr htc
  have h4 := Real.exp_pos t
  have h5 : Real.exp t * (1 - (t - s)) ≤ Real.exp s := by
    rw [h2]; exact mul_le_mul_of_nonneg_left (by linarith) h4.le
  nlinarith

theorem cosh_sub_le {s t c : ℝ} (hst : s ≤ t) (htc : t ≤ c) : Real.cosh t - Real.cosh s ≤ Real.exp c * (t - s) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 := exp_sub_le hst htc
  have h2 : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have h3 : 0 ≤ Real.exp c * (t - s) := mul_nonneg (Real.exp_pos c).le (by linarith)
  linarith

theorem sinh_sub_le {s t c : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (htc : t ≤ c) : Real.sinh t - Real.sinh s ≤ Real.exp c * (t - s) := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 := exp_sub_le hst htc
  have h2 := exp_sub_le (s := -t) (t := -s) (c := 0) (by linarith) (by linarith)
  rw [Real.exp_zero] at h2
  have h3 : (1 : ℝ) ≤ Real.exp c := Real.one_le_exp (by linarith)
  have h4 : 0 ≤ t - s := by linarith
  nlinarith

theorem cosh_le_exp {a c : ℝ} (h0 : 0 ≤ a) (hc : a ≤ c) : |Real.cosh a| ≤ Real.exp c := by
  rw [abs_of_pos (Real.cosh_pos a), Real.cosh_eq]
  have h1 : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
  have h2 := Real.exp_le_exp.mpr hc
  linarith

theorem sinh_le_exp {a c : ℝ} (h0 : 0 ≤ a) (hc : a ≤ c) : |Real.sinh a| ≤ Real.exp c := by
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0), Real.sinh_eq]
  have h1 := Real.exp_pos (-a)
  have h2 := Real.exp_le_exp.mpr hc
  linarith [Real.exp_pos a]

/-- **The sine at one working precision**: the tests succeed and the two parts have small widths. -/
theorem cgamSinPi_at {W : ℕ} (hW : 64 ≤ W) (neg odd : Bool) {A A' B : Encl} {D bv ε₀ : ℝ} (hD : D ≤ 1 / 2)
    (hA : AEncl0 A D ε₀) (hA' : AEncl0 A' (1 / 2 - D) ε₀) (h1 : AEncl (piMul W A) (D * Real.pi) ε₀)
    (h2 : AEncl (piMul W A') ((1 / 2 - D) * Real.pi) ε₀) (hH : AEncl (Encl.mul W B (Encl.pi W)) (bv * Real.pi) ε₀)
    (hHpos : IsEnclPos (Encl.mul W B (Encl.pi W)) (bv * Real.pi)) (hu : (1 / 2 : ℝ) ^ W ≤ ε₀) (hε : ε₀ ≤ 1 / 100) :
    ∃ (s : CEncl) (t : ℂ), cgamSinPi W neg odd A A' B = some s ∧ CW s t (40 * Real.exp (bv * Real.pi + 1) * ε₀) := by
  have hW0 : W ≠ 0 := by omega
  have : NeZero W := ⟨hW0⟩
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ W := by positivity
  have hε0 : 0 ≤ ε₀ := hu0.trans hu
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
  have hT : ∃ (sθ cθ : Encl) (a c : ℝ), cgamTrigPi W A A' = some (sθ, cθ) ∧ |a| ≤ 1 ∧ |c| ≤ 1 ∧ AEncl sθ a (5 * ε₀) ∧
      AEncl cθ c (5 * ε₀) := by
    obtain ⟨l, h, hl, hh, l0, k1, k2, k3⟩ := id hA
    by_cases hq : le A.2 quarterF = true
    · have hh4 : h ≤ 1 / 4 := (le_eq_true_iff hh toVal_quarterF).mp hq
      have t0 := lower hA
      have t1 := upper h1 (by nlinarith)
      obtain ⟨w1, w2⟩ := sinCos_unit_width hW0 h1 t0 t1
      refine ⟨_, _, Real.sin (D * Real.pi), Real.cos (D * Real.pi), ?_, Real.abs_sin_le_one _, Real.abs_cos_le_one _,
        w1.mono (by linarith), w2.mono (by linarith)⟩
      unfold cgamTrigPi
      rw [ite_eq_left hq, ite_eq_left (by rw [t0, t1]; rfl)]
    · have hh4 : 1 / 4 < h := not_le.mp fun hle => hq ((le_eq_true_iff hh toVal_quarterF).mpr hle)
      have t0 := lower hA'
      have t1 := upper h2 (by nlinarith)
      obtain ⟨w1, w2⟩ := sinCos_unit_width hW0 h2 t0 t1
      refine ⟨_, _, Real.cos ((1 / 2 - D) * Real.pi), Real.sin ((1 / 2 - D) * Real.pi), ?_, Real.abs_cos_le_one _,
        Real.abs_sin_le_one _, w2.mono (by linarith), w1.mono (by linarith)⟩
      unfold cgamTrigPi
      rw [ite_eq_right hq, ite_eq_left (by rw [t0, t1]; rfl)]
  obtain ⟨sθ, cθ, a, c, hT, ha1, hc1, wa, wc⟩ := hT
  set cc := bv * Real.pi + 1 with hcc
  set Kc := Real.exp cc with hKc
  have hKc1 : 1 ≤ Kc := Real.one_le_exp (by
    have := pos_of_isEnclPos hHpos
    linarith)
  have hx0 : 0 ≤ bv * Real.pi := (pos_of_isEnclPos hHpos).le
  have hEnds : EndsIn (Encl.mul W B (Encl.pi W)) (bv * Real.pi) (Set.Icc (0 : ℝ) cc) := endsIn_icc hH hHpos (by linarith)
  have chW := monoEncl_w (roundsOn_cosh.mono (Set.subset_univ _)) (monotoneOn_cosh.mono Set.Icc_subset_Ici_self) hH hEnds hW0
    (K := Kc) (Bf := Kc) (fun s _ t ht hst => cosh_sub_le hst ht.2) (by linarith) fun s hs => cosh_le_exp hs.1 hs.2
  have shW := monoEncl_w (roundsOn_sinh.mono (Set.subset_univ _)) ((Real.sinh_strictMono.monotone.monotoneOn _).mono
    (Set.subset_univ _)) hH hEnds hW0 (K := Kc) (Bf := Kc) (fun s hs t ht hst => sinh_sub_le hs.1 hst ht.2) (by linarith)
    fun s hs => sinh_le_exp hs.1 hs.2
  have ch0 := monoEncl_spec0 (roundsOn_cosh.mono (Set.subset_univ _)) monotoneOn_cosh (fun a _ => (Real.cosh_pos a).le)
    hHpos.encloses0.encloses (endsIn_ici hHpos) hW0
  have sh0 := monoEncl_spec0 (roundsOn_sinh.mono (Set.subset_univ _)) (Real.sinh_strictMono.monotone.monotoneOn _)
    (fun a ha => Real.sinh_nonneg_iff.mpr ha) hHpos.encloses0.encloses (endsIn_ici hHpos) hW0
  have hKε : Kc * ε₀ + 4 * Kc * (1 / 2 : ℝ) ^ W ≤ 5 * Kc * ε₀ := by nlinarith
  have chA := (chW.mono hKε).to0 ch0
  have shA := (shW.mono hKε).to0 sh0
  have hcb := cosh_le_exp hx0 (by linarith : bv * Real.pi ≤ cc)
  have hsb := sinh_le_exp hx0 (by linarith : bv * Real.pi ≤ cc)
  rw [abs_of_pos (Real.cosh_pos _)] at hcb
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0)] at hsb
  have hKε0 : 0 ≤ Kc * ε₀ := by positivity
  have key : 5 * ε₀ * (2 * Kc) + 2 * (5 * Kc * ε₀) + 4 * 2 * (2 * Kc) * (1 / 2 : ℝ) ^ W ≤ 40 * Kc * ε₀ := by nlinarith
  have wa' : AEncl (if neg then negE sθ else sθ) (if neg then -a else a) (5 * ε₀) := by
    cases neg
    · simpa using wa
    · simpa using wa.negE
  have ha1' : |if neg then -a else a| ≤ 1 := by
    cases neg
    · simpa using ha1
    · simpa using ha1
  have P1 := (AEncl.mulPos (W := W) wa' chA (Ba := 2) (Bb := 2 * Kc) (by linarith) (by nlinarith)).mono key
  have P2 := (AEncl.mulPos (W := W) wc shA (Ba := 2) (Bb := 2 * Kc) (by linarith) (by nlinarith)).mono key
  unfold cgamSinPi
  rw [hT]
  dsimp only
  cases odd
  · exact ⟨_, ⟨(if neg then -a else a) * Real.cosh (bv * Real.pi), c * Real.sinh (bv * Real.pi)⟩, rfl, P1, P2⟩
  · exact ⟨_, ⟨-((if neg then -a else a) * Real.cosh (bv * Real.pi)), -(c * Real.sinh (bv * Real.pi))⟩, rfl, P1.negE, P2.negE⟩

/-- **The sine converges**: from some `w` on the tests of `cgamSinPi` succeed and the widths are geometrically small, for enclosures
`A w` of `D` and `A' w` of `1/2 − D` with nonnegative lower ends. -/
theorem CoreFam.sin (F : CoreFam V X B x b) {A A' : ℕ → Encl} {D : ℝ} (hD : D ≤ 1 / 2)
    (hA : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A w) D (ε w))
    (hA' : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A' w) (1 / 2 - D) (ε w)) (neg odd : Bool) :
    ∃ (s : ℕ → CEncl) (ε : ℕ → ℝ), GS ε ∧ ∀ᶠ w in atTop, ∃ t : ℂ,
      cgamSinPi (V w) neg odd (A w) (A' w) (B w) = some (s w) ∧ CW (s w) t (ε w) := by
  have hV := F.hV
  obtain ⟨εA, gA, eA⟩ := hA
  obtain ⟨εA', gA', eA'⟩ := hA'
  have hπ : AW (fun w => Encl.pi (V w)) fun _ => Real.pi := (LW.pi hV).toAW (PB.const _)
  have aA : AW A fun _ => D := ⟨PB.const D, εA, gA, eA.mono fun w h => h.toA⟩
  have aA' : AW A' fun _ => 1 / 2 - D := ⟨PB.const _, εA', gA', eA'.mono fun w h => h.toA⟩
  obtain ⟨-, ε1, g1, e1⟩ := AW.mulPosClamp hV aA hπ (Eventually.of_forall fun _ => Real.pi_pos.le)
  obtain ⟨-, ε2, g2, e2⟩ := AW.mulPosClamp hV aA' hπ (Eventually.of_forall fun _ => Real.pi_pos.le)
  have H := LW.mul hV (F.awB.toLW_of_pos F.hb (Eventually.of_forall fun _ => le_rfl)) (LW.pi hV)
  obtain ⟨-, εH, gH, eH⟩ := H.toAW (PB.const _)
  obtain ⟨lH, glH, elH⟩ := H
  have g0 : GS fun w => εA w + εA' w + ε1 w + ε2 w + εH w + (1 / 2 : ℝ) ^ V w :=
    ((((gA.add gA').add g1).add g2).add gH).add (GS.half_pow hV)
  refine ⟨fun w => (cgamSinPi (V w) neg odd (A w) (A' w) (B w)).getD (ptEncl zero, ptEncl zero),
    fun w => 40 * Real.exp (b * Real.pi + 1) * (εA w + εA' w + ε1 w + ε2 w + εH w + (1 / 2 : ℝ) ^ V w), g0.const_mul _, ?_⟩
  filter_upwards [eA, eA', e1, e2, eH, elH, g0.eventually_le (by norm_num : (0 : ℝ) < 1 / 100)] with w kA kA' k1 k2 kH kL k0
  have n1 := kA.toA.width_nonneg
  have n2 := kA'.toA.width_nonneg
  have n3 := k1.width_nonneg
  have n4 := k2.width_nonneg
  have n5 := kH.width_nonneg
  have n6 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V w := by positivity
  obtain ⟨s, t, hs, hw⟩ := cgamSinPi_at (by have := hV w; omega : 64 ≤ V w) neg odd hD (kA.mono (by linarith)) (kA'.mono (by linarith))
    (k1.mono (by linarith)) (k2.mono (by linarith)) (kH.mono (by linarith)) kL.2.isEnclPos (by linarith) ((le_abs_self _).trans k0)
  exact ⟨t, by rw [hs]; rfl, by rw [hs]; exact hw⟩

/-- **With the reflection the enclosure of `Γ(a + ib)` converges**: `X w` encloses `1 − a`, and `a = k + d` with `|d| ≤ 1/2`. -/
theorem CoreFam.box_refl {a : ℝ} (F : CoreFam V X B (1 - a) b) {A A' : ℕ → Encl} {d : ℝ} {k : ℤ} {neg odd : Bool} (hav : a = k + d)
    (hd : |d| ≤ 1 / 2) (hneg : if neg then d ≤ 0 else 0 ≤ d) (hodd : odd = true ↔ Odd k)
    (hA : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A w) |d| (ε w))
    (hA' : ∃ ε : ℕ → ℝ, GS ε ∧ ∀ᶠ w in atTop, AEncl0 (A' w) (1 / 2 - |d|) (ε w)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      cgamBoxE (V w) w true (X w) (B w) neg odd (A w) (A' w) = some (Q w) ∧ CW (Q w) (Complex.Gamma ⟨a, b⟩) (ε w) := by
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
  have hG1 : Complex.Gamma (1 - z) ≠ 0 := fun h => hπ0 (by rw [← hrefl, h, mul_zero, mul_zero])
  rw [h1z, Complex.Gamma_conj] at hrefl hG1
  have hn : 0 < ‖Complex.sin (Real.pi * z)‖ := norm_pos_iff.mpr hSz
  have gu := GS.half_pow hV
  have tu := gu.tendsto
  have trs : Tendsto (fun w => εs w / ‖Complex.sin (Real.pi * z)‖) atTop (𝓝 0) := by
    simpa using gs.tendsto.div_const ‖Complex.sin (Real.pi * z)‖
  have tnum : Tendsto (fun w => 2 * (6 * (1 / 2 : ℝ) ^ V w) + 2 * r w + 4 * (6 * (1 / 2 : ℝ) ^ V w) * r w + 128 * (1 / 2 : ℝ) ^ V w)
      atTop (𝓝 0) :=
    tendsto_zero_congr (((((tu.const_mul 6).const_mul 2).add (tr.const_mul 2)).add (((tu.const_mul 6).const_mul 4).mul tr)).add
      (tu.const_mul 128)) (by norm_num) fun w => rfl
  have tden : Tendsto (fun w => 2 * (εs w / ‖Complex.sin (Real.pi * z)‖) + 2 * r w + 4 * (εs w / ‖Complex.sin (Real.pi * z)‖) * r w
      + 128 * (1 / 2 : ℝ) ^ V w) atTop (𝓝 0) :=
    tendsto_zero_congr ((((trs.const_mul 2).add (tr.const_mul 2)).add ((trs.const_mul 4).mul tr)).add (tu.const_mul 128))
      (by norm_num) fun w => rfl
  refine ⟨fun w => cDiv (V w) (cMul (V w) (Encl.pi (V w), ptEncl zero) (conjC (cgamRising (V w) (X w) (B w) (famShift V X B w))))
      (cMul (V w) (s w) (conjC (E w))),
    fun w => (6 * (2 * (6 * (1 / 2 : ℝ) ^ V w) + 2 * r w + 4 * (6 * (1 / 2 : ℝ) ^ V w) * r w + 128 * (1 / 2 : ℝ) ^ V w)
      + 76 * (2 * (εs w / ‖Complex.sin (Real.pi * z)‖) + 2 * r w + 4 * (εs w / ‖Complex.sin (Real.pi * z)‖) * r w
        + 128 * (1 / 2 : ℝ) ^ V w) + 404 * (1 / 2 : ℝ) ^ V w) * ‖Complex.Gamma z‖, ?_, ?_⟩
  · exact tendsto_zero_congr ((((tnum.const_mul 6).add (tden.const_mul 76)).add (tu.const_mul 404)).mul_const ‖Complex.Gamma z‖)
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
  have num := RC.mul hV0 (by linarith) hπ c3.conj (by positivity) (by linarith) (hr0 w) r1
  have den := RC.mul hV0 (by linarith) hsRC c2.conj (by positivity) rs1 (hr0 w) r1
  have hP0 := prod_add_ne_zero (x := 1 - a) hb.ne' (famShift V X B w)
  have hden0 : Complex.sin (Real.pi * z) * (starRingEnd ℂ) (Complex.Gamma u' * ∏ j ∈ range (famShift V X B w), (u' + j)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hSz (mul_ne_zero hG1 ((map_ne_zero _).mpr hP0))
  have hrs0 : 0 ≤ εs w / ‖Complex.sin (Real.pi * z)‖ := div_nonneg hεs0 hn.le
  obtain ⟨d1, d2⟩ := RC.div hV0 (by linarith) num den hden0 (by nlinarith [hr0 w, mul_nonneg hu0 (hr0 w)]) rn1
    (by nlinarith [hr0 w, mul_nonneg hrs0 (hr0 w)]) rd64
  have e : Complex.Gamma z = (Real.pi : ℂ) * (starRingEnd ℂ) (∏ j ∈ range (famShift V X B w), (u' + j))
      / (Complex.sin (Real.pi * z) * (starRingEnd ℂ) (Complex.Gamma u' * ∏ j ∈ range (famShift V X B w), (u' + j))) := by
    rw [eq_div_iff hden0, map_mul]
    linear_combination ((starRingEnd ℂ) (∏ j ∈ range (famShift V X B w), (u' + j))) * hrefl
  rw [← e] at d2
  refine ⟨?_, d2⟩
  unfold cgamBoxE
  rw [ite_eq_left hB, ite_eq_left rfl, c1, hs]
  dsimp only
  rw [ite_eq_left d1]

end Fam

/-! ### Floats -/

/-- The enclosure of an exact sum, with its width. -/
theorem sumEncl_aencl {l : List AzBigExpFloat} {v : ℝ} (hl : ListV l v) {w : ℕ} (hw : w ≠ 0) :
    AEncl (sumEncl l w) v (4 * |v| * (1 / 2 : ℝ) ^ w) ∧ (0 ≤ v → AEncl0 (sumEncl l w) v (4 * |v| * (1 / 2 : ℝ) ^ w)) := by
  have : NeZero w := ⟨hw⟩
  obtain ⟨hf, rfl⟩ := hl
  obtain ⟨lo, hlo, l1, l2⟩ := roundVal_floor_abs w (realSum l)
  obtain ⟨hi, hhi, h1, h2⟩ := roundVal_ceiling_abs w (realSum l)
  obtain ⟨lo', hlo', -, l0⟩ := roundVal_floor_spec w (realSum l)
  rw [hlo, Option.some.injEq, EReal.coe_eq_coe_iff] at hlo'
  subst hlo'
  have e1 : (sumEncl l w).1.toVal = some (lo : EReal) := by
    unfold sumEncl; dsimp only; rw [sumPrecRound_eq, spec_sum_of_finite hf]; exact hlo
  have e2 : (sumEncl l w).2.toVal = some (hi : EReal) := by
    unfold sumEncl; dsimp only; rw [sumPrecRound_eq, spec_sum_of_finite hf]; exact hhi
  exact ⟨⟨lo, hi, e1, e2, l1, h1, by linarith⟩, fun h0 => ⟨lo, hi, e1, e2, l0 h0, l1, h1, by linarith⟩⟩

/-- **The integer of the reduction is within `1/2`.** -/
theorem cgamNearInt_spec {a : AzBigExpFloat} {av : ℝ} (ha : a.toVal = some (av : EReal)) :
    |av - (cgamNearInt a).toInt| ≤ 1 / 2 := by
  obtain ⟨t1, -⟩ := truncToAzInt_spec ha
  set t := truncToAzInt a with ht
  have hT := toVal_ofAzInt t
  have l1 : ListV [a, -(ofAzInt t), halfF] (av - t.toInt + 1 / 2) :=
    (ListV.cons ha (ListV.cons (toVal_neg_of_coe hT) (ListV.single toVal_halfF))).congr (by ring)
  have l2 : ListV [ofAzInt t, halfF, -a] (t.toInt + 1 / 2 - av) :=
    (ListV.cons hT (ListV.cons toVal_halfF (ListV.single (toVal_neg_of_coe ha)))).congr (by ring)
  have h3 := abs_lt.mp t1
  unfold cgamNearInt
  rw [← ht]
  by_cases c1 : sumIsNeg [a, -(ofAzInt t), halfF] = true
  · rw [ite_eq_left c1, AzInt.toInt_sub, AzInt.toInt_one]
    have := l1.isNeg.mp c1
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · rw [ite_eq_right c1]
    have n1 : 0 ≤ av - t.toInt + 1 / 2 := not_lt.mp fun h => c1 (l1.isNeg.mpr h)
    by_cases c2 : sumIsNeg [ofAzInt t, halfF, -a] = true
    · rw [ite_eq_left c2, AzInt.toInt_add, AzInt.toInt_one]
      have := l2.isNeg.mp c2
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · rw [ite_eq_right c2]
      have n2 : 0 ≤ t.toInt + 1 / 2 - av := not_lt.mp fun h => c2 (l2.isNeg.mpr h)
      rw [abs_le]
      constructor <;> linarith

theorem pb_cgamPrecOf (e : ℕ) : PB fun w => (cgamPrecOf e w : ℝ) := by
  refine ((PB.natCast.const_mul 7).add (PB.const (3 * e + 68))).of_abs_le fun w => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  have h1 : lnGammaShiftExp w ≤ w + 1 := by
    unfold lnGammaShiftExp
    have := log2_le_self (w / 4)
    omega
  have h2 := log2_le_self w
  have h3 := log2_le_self (e + lnGammaShiftExp w)
  have h4 : cgamPrecOf e w ≤ 7 * w + (3 * e + 68) := by unfold cgamPrecOf; omega
  have : (cgamPrecOf e w : ℝ) ≤ ((7 * w + (3 * e + 68) : ℕ) : ℝ) := by exact_mod_cast h4
  push_cast at this
  linarith

/-- **The enclosure of `Γ(a + ib)` for floats converges**: from some working precision on it is found, and its widths tend to `0`. -/
theorem cgamBox_conv {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal)) (hb : b.toVal = some (bv : EReal))
    (hb0 : 0 < bv) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      cgamBox a b w = some (Q w) ∧ CW (Q w) (Complex.Gamma ⟨av, bv⟩) (ε w) := by
  have hBf : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atTop, AEncl (ptEncl b) bv (C * (1 / 2 : ℝ) ^ cgamPrec a b w) :=
    ⟨0, le_rfl, Eventually.of_forall fun w => ⟨bv, bv, hb, hb, le_rfl, le_rfl, by simp⟩⟩
  by_cases hhalf : le halfF a = true
  · have hx : 1 / 2 ≤ av := (le_eq_true_iff toVal_halfF ha).mp hhalf
    have F : CoreFam (cgamPrec a b) (fun _ => ptEncl a) (fun _ => ptEncl b) av bv :=
      { hV := le_cgamPrec a b, hVpb := pb_cgamPrecOf _, hx := by linarith, hb := hb0
        hX := ⟨0, le_rfl, Eventually.of_forall fun w => ⟨av, av, ha, ha, le_rfl, le_rfl, by simp⟩⟩, hB := hBf }
    obtain ⟨Q, ε, tε, h⟩ := F.box_direct
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold cgamBox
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
    obtain ⟨Q, ε, tε, h⟩ := F.box_refl (k := (cgamNearInt a).toInt) (d := av - (cgamNearInt a).toInt)
      (neg := sumIsNeg [a, -(ofAzInt (cgamNearInt a))]) (odd := (cgamNearInt a).isOdd)
      (A := fun w => sumEncl (cgamAbsD a) (cgamPrec a b w)) (A' := fun w => sumEncl (halfF :: negL (cgamAbsD a)) (cgamPrec a b w))
      (by ring) hd hneg (AzInt.isOdd_iff _)
      ⟨_, gu.const_mul _, Eventually.of_forall fun w =>
        (sumEncl_aencl hD (hV0 w)).2 (abs_nonneg _)⟩
      ⟨_, gu.const_mul _, Eventually.of_forall fun w =>
        (sumEncl_aencl hA'l (hV0 w)).2 (by linarith)⟩
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold cgamBox
    rw [ite_eq_right hhalf]
    exact hw

/-! ### The loop ends -/

/-- **A family of enclosures whose widths tend to `0` decides the rounding** at some working precision `w₀ 2^f ≥ N`, when the value is
no rounding boundary. -/
theorem enclFam_isSome_exists {A : ℕ → Encl} {v : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hA : ∀ᶠ w in atTop, AEncl (A w) v (ε w))
    (p : ℕ) [NeZero p] (mode : RoundingMode) (hvB : ((v : ℝ) : EReal) ∉ floatSet (p + 1)) (w₀ : ℕ) (hw₀ : 0 < w₀) (N : ℕ) :
    ∃ f : ℕ, N ≤ w₀ * 2 ^ f ∧
      (roundingPossible (listApprox [] A (w₀ * 2 ^ f)).1 (listApprox [] A (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have hv0 : v ≠ 0 := fun h => hvB (by rw [h]; exact zero_mem_floatSet _)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hA
  set W₀ := max (max M N) 64 with hW₀
  have hpow : ∀ n, n ≤ w₀ * 2 ^ n := fun n => (Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_left _ hw₀)
  have tε' : Tendsto (fun w => ε w + 5 * (2 * (|v| + ε w) + 1) * (1 / 2 : ℝ) ^ w) atTop (𝓝 0) := by
    have t1 : Tendsto (fun w : ℕ => (1 / 2 : ℝ) ^ w) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have t2 := ((((hε.const_add |v|).const_mul 2).add_const 1).const_mul 5).mul t1
    exact tendsto_zero_congr (hε.add t2) (by simp) fun w => rfl
  obtain ⟨f, hf⟩ := exists_isSome_of_not_mem_threshold p mode (fun w => listApprox [] A w) hv0 hvB _ tε' W₀
    (fun w hw => by
      obtain ⟨l, h, hl, hh, k1, k2, k3⟩ := hM w (by omega)
      obtain ⟨lv, hv, h1, h2, h3, h4, h5⟩ := listApprox_spec (l := []) (fun x hx => by simp at hx) (A := A) (w := w)
        (x := v) (δ := ε w) ⟨l, h, hl, hh, k1, k2, k3⟩ (by omega)
      rw [realSum_nil, zero_add] at h3 h4
      exact ⟨lv, hv, h1, h2, h3.le, h4, h5⟩)
    (w₀ * 2 ^ W₀) (by positivity)
  refine ⟨W₀ + f, ?_, ?_⟩
  · have := hpow (W₀ + f)
    omega
  · rw [pow_add, ← mul_assoc]
    exact hf

end Azurite.AzBigExpFloat
