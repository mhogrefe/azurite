/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GenPochhammerNear
public import Azurite.AzBigExpFloat.Equiv.PochhammerNear
public import Azurite.AzBigExpFloat.Equiv.PsiCell
public import Azurite.AzBigExpFloat.Equiv.GammaQuotNear
public import Azurite.AzBigExpFloat.Equiv.Digamma

@[expose] public section

/-!
# Equivalence: `Γ(x + y)/Γ(x)` close to a simple value

`genPochNear?_eq`: when the paths of `GenPochhammerNear.lean` answer, they answer with the correct
rounding.  The estimates are in `Equiv/GammaQuotNear.lean`.
-/

namespace Azurite.AzBigExpFloat

open Azurite.DLMF (psiR)

/-- `e^η` near `1`, from `2|η| ≤ δ ≤ 1`. -/
theorem exp_near {η δ : ℝ} (h : 2 * |η| ≤ δ) (hδ : δ ≤ 1) :
    (0 < η → 1 < Real.exp η ∧ Real.exp η ≤ 1 + δ) ∧ (η < 0 → 1 - δ ≤ Real.exp η ∧ Real.exp η < 1) := by
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := η) (by linarith [abs_nonneg η])
  have h3 := abs_le.mp h2
  have h4 : η ^ 2 ≤ |η| := by rw [← sq_abs]; nlinarith [abs_nonneg η]
  constructor
  · intro h0
    rw [abs_of_pos h0] at h h4
    exact ⟨Real.one_lt_exp_iff.mpr h0, by linarith [h3.2]⟩
  · intro h0
    exact ⟨by linarith [Real.add_one_le_exp η, abs_of_neg h0, abs_nonneg η], Real.exp_lt_one_iff.mpr h0⟩

/-- `e^(−qy)/(1 + u)` for tiny `y` and `u`: it is within `8δ` of `1`, and its side is that of `e^(−qy)` or that
of `1/(1 + u)`, if the two agree or one of them dominates. -/
theorem tinyX_factor {q y u δ : ℝ} (q1 : 1 / 8 ≤ q) (q2 : q ≤ 15 / 16) (hy : |y| ≤ δ) (hu : |u| ≤ δ) (hδ : δ ≤ 1 / 64)
    (hy0 : y ≠ 0) :
    1 - 8 * δ ≤ Real.exp (-(q * y)) / (1 + u) ∧ Real.exp (-(q * y)) / (1 + u) ≤ 1 + 8 * δ ∧
      (0 < u * y ∨ 32 * |u| ≤ |y| → (0 < y → Real.exp (-(q * y)) / (1 + u) < 1) ∧
        (y < 0 → 1 < Real.exp (-(q * y)) / (1 + u))) ∧
      (16 * |y| ≤ |u| → (0 < u → Real.exp (-(q * y)) / (1 + u) < 1) ∧
        (u < 0 → 1 < Real.exp (-(q * y)) / (1 + u))) := by
  have hyp := abs_pos.mpr hy0
  obtain ⟨y1, y2⟩ := abs_le.mp hy
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have h1u : 0 < 1 + u := by linarith
  have hqy : |q * y| ≤ |y| := by rw [abs_mul, abs_of_pos (by linarith : 0 < q)]; nlinarith
  have he := Real.abs_exp_sub_one_sub_id_le (x := -(q * y)) (by rw [abs_neg]; linarith)
  have hsq : (-(q * y)) ^ 2 ≤ |y| / 64 := by
    rw [neg_sq, ← sq_abs]; nlinarith [abs_nonneg (q * y)]
  obtain ⟨e1, e2⟩ := abs_le.mp (he.trans hsq)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(q * y)) := ⟨_, rfl⟩
  rw [← hE] at e1 e2 ⊢
  obtain ⟨z1, z2⟩ := abs_le.mp hqy
  refine ⟨by rw [le_div_iff₀ h1u]; nlinarith, by rw [div_le_iff₀ h1u]; nlinarith, fun hh => ⟨fun h => ?_, fun h => ?_⟩,
    fun hh => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [div_lt_one h1u]
    rw [abs_of_pos h] at hh e2
    have hu' : -(y / 32) ≤ u := by
      rcases hh with hh | hh
      · have := (pos_iff_pos_of_mul_pos hh).mpr h; linarith
      · linarith [(abs_le.mp (le_refl |u|)).1]
    nlinarith
  · rw [one_lt_div h1u]
    rw [abs_of_neg h] at hh e1
    have hu' : u ≤ -y / 32 := by
      rcases hh with hh | hh
      · have := neg_of_mul_pos_left hh h.le; linarith
      · linarith [(abs_le.mp (le_refl |u|)).2]
    nlinarith
  · rw [div_lt_one h1u]
    rw [abs_of_pos h] at hh
    linarith
  · rw [one_lt_div h1u]
    rw [abs_of_neg h] at hh
    linarith

/-- What `isTiny4` says. -/
theorem isTiny4_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (h : isTiny4 x = true) :
    |xv| < 1 / 16 := by
  unfold isTiny4 at h
  rw [lt_eq_true_iff (toVal_abs_of_coe hx) (toVal_shiftLeft_of_toVal toVal_one' _), AzInt.toInt_ofInt] at h
  refine h.trans_eq ?_
  norm_num

/-- The directed roundings of `ψ`, when they are numbers. -/
theorem digammaRound_le {t : AzBigExpFloat} {tv : ℝ} (ht : t.toVal = some (tv : EReal)) (h0 : ∀ m : ℕ, tv ≠ -m) (mode : RoundingMode)
    (hnan : (digammaPrecRound t 64 mode).1 ≠ nan) :
    digammaPrecRound t 64 mode = roundVal 64 mode (some ((psiR tv : ℝ) : EReal)) := by
  have : NeZero 64 := ⟨by norm_num⟩
  have ht0 : tv ≠ 0 := by simpa using h0 0
  rcases digammaPrecRound_eq_or t 64 mode with h | h
  · rw [h]
    have hz : ¬ t.isZero = true := fun hz => by
      have := (isZero_iff_toVal t).mp hz
      rw [ht, Option.some.injEq, EReal.coe_eq_zero] at this; exact ht0 this
    unfold Spec.nanIf
    rw [ite_eq_right hz, ht, Option.bind_some, Spec.digamma_coe ht0]
    rintro ⟨hneg, k, hk⟩
    have hk0 : k ≤ 0 := by
      have : (k : ℝ) < 0 := hk ▸ hneg
      have : k < 0 := by exact_mod_cast this
      omega
    exact h0 k.natAbs (by rw [hk, Nat.cast_natAbs, abs_of_nonpos hk0]; push_cast; ring)
  · rw [h] at hnan; exact absurd rfl hnan

section
variable {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
  {p : ℕ} [NeZero p] {mode : RoundingMode} {r : AzBigExpFloat × Ordering}
include hx hy

theorem genPochHuge?_eq (hy0 : yv ≠ 0) (hy1 : yv ≠ 1) (h : genPochHuge? x y p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma (xv + yv) / Real.Gamma xv : ℝ) : EReal)) := by
  unfold genPochHuge? at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hs, hn⟩, he⟩ := hc
  obtain ⟨E, hE⟩ : ∃ E, E = (expOf x).abs.toNat := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = posExp (expOf y) := ⟨_, rfl⟩
  rw [← hk] at h he
  rw [← hE] at h he
  have hET : (expOf x).toInt = E := by rw [toInt_eq_of_sign, ite_eq_left hs, hE]
  have hx0 : xv ≠ 0 := by
    rintro rfl
    cases x with
    | nan => simp at hx
    | infinity s => cases s <;> simp at hx
    | zero =>
      have h0 : (expOf zero).abs.toNat = 0 := by decide
      rw [h0] at hE; omega
    | finite s e q m hv =>
      rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
      exact finiteVal_ne_zero s e hv hx
  have hxp : 0 < xv := lt_of_le_of_ne ((toVal_sign_of_isNegative hx).2 hn) hx0.symm
  obtain ⟨hlo, -⟩ := abs_bounds_expOf hx hx0
  rw [hET, abs_of_pos hxp] at hlo
  have hyk : |yv| ≤ 2 ^ k := by
    refine (abs_lt_two_zpow_expOf hy).le.trans ?_
    rw [← zpow_natCast]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    rw [toInt_eq_of_sign, hk, posExp]
    split_ifs <;> simp
  have hyp : 0 < |yv| := abs_pos.mpr hy0
  have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h1 : (2 : ℝ) ^ ((E : ℤ) - 1) = 8 * (2 ^ k) ^ 2 * 2 ^ (E - (2 * k + 4)) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← zpow_natCast]; congr 1; omega
  have h2 : (1 : ℝ) ≤ 2 ^ (E - (2 * k + 4)) := one_le_pow₀ (by norm_num)
  rw [h1] at hlo
  have hxy : 2 * |yv| ≤ xv := by nlinarith [sq_nonneg ((2 : ℝ) ^ k), mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 * (2 ^ k) ^ 2 by positivity)]
  obtain ⟨η, e, hη, hside⟩ := gamma_quot_huge hxp hy0 hy1 hxy
  have hδ : 2 * |η| ≤ (1 / 2 : ℝ) ^ (E - (2 * k + 4)) := by
    have h3 : 2 * |yv| * (|yv| + 1) ≤ 4 * (2 ^ k) ^ 2 := by nlinarith
    have h4 : |η| ≤ 4 * (2 ^ k) ^ 2 / xv := hη.trans (by gcongr)
    have h5 : 2 * (4 * ((2 : ℝ) ^ k) ^ 2 / xv) ≤ (1 / 2 : ℝ) ^ (E - (2 * k + 4)) := by
      rw [one_div, inv_pow, ← mul_div_assoc, div_le_iff₀ hxp, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hδ1 : (1 / 2 : ℝ) ^ (E - (2 * k + 4)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨n1, n2⟩ := exp_near hδ hδ1
  have hup : (lt y zero || lt one y) = true ↔ yv < 0 ∨ 1 < yv := by
    rw [Bool.or_eq_true, lt_eq_true_iff hy toVal_zero', lt_eq_true_iff toVal_one' hy]
  rw [e]
  refine firstSome?_eq (fun P hP r hr => ?_) 3 _ (by unfold nearGuard zivGuardBits; omega) r h
  refine nearFactor?_eq (powEncl_isEncl hx hy hxp hP) hP (fun hb => n1 ?_) (fun hb => n2 ?_) hr
  · rw [ite_eq_left (hup.mp hb)] at hside; exact hside
  · rw [ite_eq_right (fun h => by rw [hup.mpr h] at hb; cases hb)] at hside; exact hside

theorem genPochTinyY?_eq (hy0 : yv ≠ 0) (h : genPochTinyY? x y p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma (xv + yv) / Real.Gamma xv : ℝ) : EReal)) := by
  unfold genPochTinyY? at h
  dsimp only at h
  split at h
  swap
  · cases h
  obtain ⟨P, hP⟩ : ∃ P, P = p + nearGuard + x.precision?.getD 1 := ⟨_, rfl⟩
  rw [← hP] at h
  have : NeZero P := ⟨by rw [hP]; unfold nearGuard zivGuardBits; omega⟩
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = if lt y zero = true then (addPrecRound x y P .Floor).1 else x := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = if lt y zero = true then x else (addPrecRound x y P .Ceiling).1 := ⟨_, rfl⟩
  rw [← hlo, ← hhi] at h
  obtain ⟨lv, hv, hlv, hhv, m1, m2⟩ : ∃ lv hv : ℝ, lo.toVal = some (lv : EReal) ∧ hi.toVal = some (hv : EReal) ∧
      xv ∈ Set.Icc lv hv ∧ xv + yv ∈ Set.Icc lv hv := by
    by_cases hn : lt y zero = true
    · obtain ⟨a, ha, ha1⟩ := addFloor_le hx hy P
      have hyn := (lt_eq_true_iff hy toVal_zero').mp hn
      rw [ite_eq_left hn] at hlo hhi
      exact ⟨a, xv, hlo ▸ ha, hhi ▸ hx, ⟨by linarith, le_rfl⟩, ⟨ha1, by linarith⟩⟩
    · obtain ⟨a, ha, ha1⟩ := addCeiling_ge hx hy P
      have hyn := not_lt.mp fun h => hn ((lt_eq_true_iff hy toVal_zero').mpr h)
      rw [ite_eq_right hn] at hlo hhi
      exact ⟨xv, a, hlo ▸ hx, hhi ▸ ha, ⟨le_rfl, by linarith⟩, ⟨by linarith, ha1⟩⟩
  have hlh : lv ≤ hv := m1.1.trans m1.2
  split at h
  swap
  · cases h
  rename_i hcell
  obtain ⟨hnp, hmono⟩ := sameCell_spec hlv hhv hcell
  obtain ⟨l, hl⟩ : ∃ l, l = (digammaPrecRound lo 64 .Floor).1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (digammaPrecRound hi 64 .Ceiling).1 := ⟨_, rfl⟩
  rw [← hl, ← hu] at h
  obtain ⟨D, hD⟩ : ∃ D, D = if lt zero l = true then u else l := ⟨_, rfl⟩
  rw [← hD] at h
  split at h
  swap
  · cases h
  rename_i hside
  rw [Bool.and_eq_true] at hside
  obtain ⟨hlu, hside⟩ := hside
  split at h
  swap
  · cases h
  rename_i ht
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht
  obtain ⟨ts, tb⟩ := ht
  have h64 : NeZero 64 := ⟨by norm_num⟩
  have hl' : l ≠ nan → ∃ a : ℝ, l.toVal = some (a : EReal) ∧ a ≤ psiR lv := fun hn => by
    obtain ⟨a, ha, ha1, -⟩ := roundVal_floor_spec 64 (psiR lv)
    exact ⟨a, by rw [hl, digammaRound_le hlv (hnp lv ⟨le_rfl, hlh⟩) _ (hl ▸ hn)]; exact ha, ha1⟩
  have hu' : u ≠ nan → ∃ a : ℝ, u.toVal = some (a : EReal) ∧ psiR hv ≤ a := fun hn => by
    obtain ⟨a, ha, ha1⟩ := roundVal_ceiling_spec 64 (psiR hv)
    exact ⟨a, by rw [hu, digammaRound_le hhv (hnp hv ⟨hlh, le_rfl⟩) _ (hu ▸ hn)]; exact ha, ha1⟩
  have hyb := abs_lt_two_zpow_expOf hy
  have hone : IsEncl (Encl.exact one) 1 := ⟨1, 1, toVal_one', toVal_one', le_rfl, le_rfl⟩
  have hny : lt y zero = true ↔ yv < 0 := lt_eq_true_iff hy toVal_zero'
  have hPp : 0 < p + nearGuard := by unfold nearGuard zivGuardBits; omega
  -- the common end
  have fin {D : AzBigExpFloat} {Dv : ℝ} (hD : D.toVal = some (Dv : EReal)) {θ : ℝ}
      (e : Real.Gamma (xv + yv) / Real.Gamma xv = Real.exp (yv * θ)) (hθ : |θ| ≤ |Dv|)
      (htD : (expOf y + expOf D + 1).sign = false) {up : Bool} (hup : up = true → 0 < yv * θ) (hdn : up = false → yv * θ < 0)
      (hr : nearFactor? (Encl.exact one) up (expOf y + expOf D + 1).abs.toNat (p + nearGuard) p mode = some r) :
      r = roundVal p mode (some ((Real.Gamma (xv + yv) / Real.Gamma xv : ℝ) : EReal)) := by
    obtain ⟨t, htd⟩ : ∃ t, t = (expOf y + expOf D + 1).abs.toNat := ⟨_, rfl⟩
    have hT : (expOf y).toInt + (expOf D).toInt + 1 = -(t : ℤ) := by
      have h1 : (expOf y + expOf D + 1).toInt = -(t : ℤ) := by rw [toInt_eq_of_sign, htD, htd]; simp
      rw [← h1, AzInt.toInt_add, AzInt.toInt_add]; rfl
    rw [← htd] at hr
    have hb : 2 * |yv * θ| ≤ (1 / 2 : ℝ) ^ t := by
      have h2 := abs_lt_two_zpow_expOf hD
      have h3 : (1 / 2 : ℝ) ^ t = 2 * ((2 : ℝ) ^ (expOf y).toInt * 2 ^ (expOf D).toInt) := by
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, ← hT, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one]; ring
      rw [h3, abs_mul]
      have := mul_le_mul hyb.le (hθ.trans h2.le) (abs_nonneg _) (by positivity)
      linarith
    obtain ⟨n1, n2⟩ := exp_near hb (pow_le_one₀ (by norm_num) (by norm_num))
    have := nearFactor?_eq hone hPp (fun hb => n1 (hup hb)) (fun hb => n2 (hdn hb)) hr
    rwa [one_mul, ← e] at this
  by_cases hpos : lt zero l = true
  · rw [hpos] at h
    have hln : l ≠ nan := fun h0 => by rw [h0] at hpos; simp [lt, partialCompare] at hpos
    obtain ⟨a, ha, ha1⟩ := hl' hln
    have ha0 := (lt_eq_true_iff toVal_zero' ha).mp hpos
    have hun : u ≠ nan := fun h0 => by rw [h0] at hlu; cases l <;> simp [le, partialCompare] at hlu
    rw [ite_eq_left hpos] at hD
    rw [hD] at ts h
    obtain ⟨b, hb, hb1⟩ := hu' hun
    obtain ⟨θ, e, t1, t2⟩ := gamma_quot_tiny_y hnp m1 m2 (l := a) (u := b)
      (fun t ht => ⟨ha1.trans (hmono ⟨le_rfl, hlh⟩ ht ht.1), (hmono ht ⟨hlh, le_rfl⟩ ht.2).trans hb1⟩) hy0
    have hθ0 : 0 < θ := ha0.trans_le t1
    refine fin hb e (by rw [abs_of_pos hθ0, abs_of_pos (hθ0.trans_le t2)]; exact t2) ts (up := true != lt y zero) (fun hb => ?_) (fun hb => ?_) h
    · have : ¬ yv < 0 := fun h => by rw [hny.mpr h] at hb; cases hb
      exact mul_pos (lt_of_le_of_ne (not_lt.mp this) hy0.symm) hθ0
    · have : yv < 0 := hny.mp (by cases h : lt y zero <;> simp [h] at hb ⊢)
      exact mul_neg_of_neg_of_pos this hθ0
  · rw [Bool.not_eq_true] at hpos
    rw [ite_eq_right (by rw [hpos]; simp)] at hD
    rw [hD] at ts h
    rw [hpos] at h hside
    rw [Bool.false_or] at hside
    have hun : u ≠ nan := fun h0 => by rw [h0] at hside; simp [lt, partialCompare] at hside
    obtain ⟨b, hb, hb1⟩ := hu' hun
    have hb0 := (lt_eq_true_iff hb toVal_zero').mp hside
    have hln : l ≠ nan := fun h0 => by rw [h0] at hlu; simp [le, partialCompare] at hlu
    obtain ⟨a, ha, ha1⟩ := hl' hln
    obtain ⟨θ, e, t1, t2⟩ := gamma_quot_tiny_y hnp m1 m2 (l := a) (u := b)
      (fun t ht => ⟨ha1.trans (hmono ⟨le_rfl, hlh⟩ ht ht.1), (hmono ht ⟨hlh, le_rfl⟩ ht.2).trans hb1⟩) hy0
    have hθ0 : θ < 0 := t2.trans_lt hb0
    refine fin ha e (by rw [abs_of_neg hθ0, abs_of_neg (t1.trans_lt hθ0)]; linarith) ts (up := false != lt y zero) (fun hb => ?_) (fun hb => ?_) h
    · have : yv < 0 := hny.mp (by cases h : lt y zero <;> simp [h] at hb ⊢)
      exact mul_pos_of_neg_of_neg this hθ0
    · have : ¬ yv < 0 := fun h => by rw [hny.mpr h] at hb; cases hb
      exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.mp this) hy0.symm) hθ0

theorem genPochTiny?_eq (hx0 : xv ≠ 0) (hy0 : yv ≠ 0) (h : genPochTiny? x y p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma (xv + yv) / Real.Gamma xv : ℝ) : EReal)) := by
  unfold genPochTiny? at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hs, he⟩, hx4⟩ := hc
  obtain ⟨E, hE⟩ : ∃ E, E = (expOf y).abs.toNat := ⟨_, rfl⟩
  rw [← hE] at h he
  have hET : (expOf y).toInt = -(E : ℤ) := by rw [toInt_eq_of_sign, ite_eq_right (by rw [hs]; simp), hE]
  have hyb := abs_lt_two_zpow_expOf hy
  rw [hET, zpow_neg, zpow_natCast] at hyb
  have hx4' := isTiny4_spec hx hx4
  have hxn : lt x zero = true ↔ xv < 0 := lt_eq_true_iff hx toVal_zero'
  have hyn : lt y zero = true ↔ yv < 0 := lt_eq_true_iff hy toVal_zero'
  refine firstSome?_eq (fun P hP r hr => ?_) 2 _ (by unfold nearGuard zivGuardBits; omega) r h
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨lv, hlo, hl1⟩ := addFloor_le hx hy P
  obtain ⟨hv, hhi, hh1⟩ := addCeiling_ge hx hy P
  generalize (addPrecRound x y P .Floor).1 = lo at hr hlo
  generalize (addPrecRound x y P .Ceiling).1 = hi at hr hhi
  split at hr
  swap
  · cases hr
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨t1, t2⟩, hside⟩ := hc
  have t1' := isTiny4_spec hlo t1
  have t2' := isTiny4_spec hhi t2
  have hlon : lt zero lo = true ↔ 0 < lv := lt_eq_true_iff toVal_zero' hlo
  have hhin : lt hi zero = true ↔ hv < 0 := lt_eq_true_iff hhi toVal_zero'
  have hs4 : |xv + yv| < 1 / 16 := by
    rw [abs_lt] at t1' t2' ⊢; constructor <;> linarith [t1'.1, t2'.2]
  have hs0 : xv + yv ≠ 0 := by
    rcases hside with h | h
    · have := hlon.mp h; linarith
    · have := hhin.mp h; linarith
  obtain ⟨q, e, q1, q2⟩ := gamma_quot_tiny hx4'.le hs4.le hx0 hs0 hy0
  have hyp := abs_pos.mpr hy0
  have hδ : 2 * |(-(q * yv))| ≤ (1 / 2 : ℝ) ^ (E - 1) := by
    have h3 : (1 / 2 : ℝ) ^ (E - 1) = 2 * ((2 : ℝ) ^ E)⁻¹ := by
      have : (2 : ℝ) ^ E = 2 ^ (E - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      rw [this, one_div, inv_pow]; field_simp
    rw [h3, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < q)]
    nlinarith
  obtain ⟨n1, n2⟩ := exp_near hδ (pow_le_one₀ (by norm_num) (by norm_num))
  have hab := toVal_abs_of_coe hx
  -- the enclosure of `|x|/|x + y|`
  obtain ⟨a, b, av, bv, ha, hb, hda, hdb, ha0, h1, h2⟩ : ∃ (a b : AzBigExpFloat) (av bv : ℝ),
      a = (if lt hi zero = true then -hi else lo) ∧ b = (if lt hi zero = true then -lo else hi) ∧
      a.toVal = some (av : EReal) ∧ b.toVal = some (bv : EReal) ∧ 0 < av ∧ av ≤ |xv + yv| ∧ |xv + yv| ≤ bv := by
    by_cases hn : lt hi zero = true
    · have h0 := hhin.mp hn
      refine ⟨-hi, -lo, -hv, -lv, by rw [ite_eq_left hn], by rw [ite_eq_left hn], toVal_neg_coe hhi, toVal_neg_coe hlo, by linarith, ?_, ?_⟩ <;>
        rw [abs_of_neg (by linarith)] <;> linarith
    · have h0 := hlon.mp (hside.resolve_right hn)
      refine ⟨lo, hi, lv, hv, by rw [ite_eq_right hn], by rw [ite_eq_right hn], hlo, hhi, h0, ?_, ?_⟩ <;>
        rw [abs_of_pos (by linarith)] <;> linarith
  rw [← ha, ← hb] at hr
  obtain ⟨l, hl, hl1', -⟩ := divFloor_abs hab hdb (by linarith : bv ≠ 0) P
  obtain ⟨u, hu, hu1, -⟩ := divCeiling_abs hab hda ha0.ne' P
  have hsp : 0 < |xv + yv| := ha0.trans_le h1
  have hC : IsEncl ((divPrecRound x.abs b P .Floor).1, (divPrecRound x.abs a P .Ceiling).1) (|xv| / |xv + yv|) :=
    ⟨l, u, hl, hu, hl1'.trans (by gcongr), le_trans (by gcongr) hu1⟩
  refine nearSigned?_eq hC hP (fun hb => n1 ?_) (fun hb => n2 ?_) ?_ hr
  · have := hyn.mp hb; nlinarith
  · have : ¬ yv < 0 := fun h => by rw [hyn.mpr h] at hb; cases hb
    have := lt_of_le_of_ne (not_lt.mp this) hy0.symm
    nlinarith
  · rw [e]
    have hsn : lt hi zero = true ↔ xv + yv < 0 := by
      rw [hhin]
      constructor
      · intro h; linarith
      · intro h
        rcases hside with h' | h'
        · have := hlon.mp h'; linarith
        · exact hhin.mp h'
    have key : xv / (xv + yv) = (if (lt hi zero != lt x zero) = true then -1 else 1) * (|xv| / |xv + yv|) := by
      cases c1 : lt hi zero <;> cases c2 : lt x zero
      · have a1 : ¬ xv + yv < 0 := fun h => by rw [hsn.mpr h] at c1; cases c1
        have a2 : ¬ xv < 0 := fun h => by rw [hxn.mpr h] at c2; cases c2
        rw [abs_of_nonneg (not_lt.mp a1), abs_of_nonneg (not_lt.mp a2)]; simp
      · have a1 : ¬ xv + yv < 0 := fun h => by rw [hsn.mpr h] at c1; cases c1
        rw [abs_of_nonneg (not_lt.mp a1), abs_of_neg (hxn.mp c2)]; simp [neg_div]
      · have a2 : ¬ xv < 0 := fun h => by rw [hxn.mpr h] at c2; cases c2
        rw [abs_of_neg (hsn.mp c1), abs_of_nonneg (not_lt.mp a2), div_neg]; simp
      · rw [abs_of_neg (hsn.mp c1), abs_of_neg (hxn.mp c2), neg_div_neg_eq]; simp
    rw [key]; ring

theorem genPochTinyX?_eq (hx0 : xv ≠ 0) (hy0 : yv ≠ 0) (h : genPochTinyX? x y p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma (xv + yv) / Real.Gamma xv : ℝ) : EReal)) := by
  unfold genPochTinyX? at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, Bool.not_eq_true',
    lt_eq_true_iff toVal_zero' hx] at hc
  obtain ⟨⟨⟨⟨hs, he⟩, hgs⟩, hg⟩, hdom⟩ := hc
  obtain ⟨E, hE⟩ : ∃ E, E = (expOf y).abs.toNat := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (expOf y - expOf x).abs.toNat := ⟨_, rfl⟩
  rw [← hE, ← hG] at h hdom
  rw [← hE] at he
  rw [← hG] at hg
  have hg72 : 72 ≤ nearGuard := by decide
  have hET : (expOf y).toInt = -(E : ℤ) := by rw [toInt_eq_of_sign, ite_eq_right (by rw [hs]; simp), hE]
  have hGT : (expOf y).toInt - (expOf x).toInt = G := by
    have h1 : (expOf y - expOf x).toInt = G := by rw [toInt_eq_of_sign, ite_eq_left hgs, hG]
    rw [← h1, AzInt.toInt_sub]
  obtain ⟨yb1, yb2⟩ := abs_bounds_expOf hy hy0
  obtain ⟨xb1, xb⟩ := abs_bounds_expOf hx hx0
  have hyp := abs_pos.mpr hy0
  have hxp := abs_pos.mpr hx0
  obtain ⟨m, hm⟩ : ∃ m, m = min E (G - 1) := ⟨_, rfl⟩
  have hm8 : 75 ≤ m := by rw [hm]; exact le_min (by omega) (by omega)
  rw [← hm] at h
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 / 2 : ℝ) ^ m := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδs : δ ≤ 1 / 64 := by
    rw [hδ]
    calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 64 := by norm_num
  have hyδ : |yv| ≤ δ := by
    refine yb2.le.trans ?_
    rw [hδ, hET, one_div, inv_pow, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by rw [hm]; exact min_le_left _ _))
  -- `u = x/y`
  have hu1 : |xv / yv| ≤ (2 : ℝ) ^ (-((G : ℤ) - 1)) := by
    rw [abs_div, div_le_iff₀ hyp]
    refine xb.le.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left yb1 (by positivity)))
    rw [← zpow_add₀ two_ne_zero]; congr 1; omega
  have hu2 : (2 : ℝ) ^ (-((G : ℤ) + 1)) ≤ |xv / yv| := by
    rw [abs_div, le_div_iff₀ hyp]
    refine le_trans (mul_le_mul_of_nonneg_left yb2.le (by positivity)) (le_trans (le_of_eq ?_) xb1)
    rw [← zpow_add₀ two_ne_zero]; congr 1; omega
  have huδ : |xv / yv| ≤ δ := by
    refine hu1.trans ?_
    rw [hδ, one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have := min_le_right E (G - 1)
    omega
  have hxy : |xv| ≤ δ * |yv| := by rwa [abs_div, div_le_iff₀ hyp] at huδ
  have hxs : |xv| ≤ δ := by nlinarith
  have hs0 : xv + yv ≠ 0 := by
    intro h0
    have : yv = -xv := by linarith
    rw [this, abs_neg] at hxy; nlinarith
  have hsb : |xv + yv| ≤ 1 / 16 := (abs_add_le _ _).trans (by linarith)
  obtain ⟨q, e, q1, q2⟩ := gamma_quot_tiny (by linarith) hsb hx0 hs0 hy0
  have hyn : lt y zero = true ↔ yv < 0 := lt_eq_true_iff hy toVal_zero'
  have hxn : lt x zero = true ↔ xv < 0 := lt_eq_true_iff hx toVal_zero'
  have h8 : (1 / 2 : ℝ) ^ (m - 3) = 8 * δ := by
    have : (1 / 2 : ℝ) ^ m = (1 / 2) ^ (m - 3) * (1 / 2) ^ 3 := by rw [← pow_add]; congr 1; omega
    rw [hδ, this]; ring
  obtain ⟨b1, b2, bA, bB⟩ := tinyX_factor q1 q2 hyδ huδ hδs hy0
  have hFe : yv / (xv + yv) * Real.exp (-(q * yv)) = Real.exp (-(q * yv)) / (1 + xv / yv) := by
    have : 1 + xv / yv = (xv + yv) / yv := by field_simp; ring
    rw [this]; field_simp
  have hya := toVal_abs_of_coe hy
  have hxa := toVal_abs_of_coe hx
  obtain ⟨up, hup⟩ : ∃ up, up = if E + 8 ≤ G then lt y zero else (lt x zero != lt y zero) := ⟨_, rfl⟩
  rw [← hup] at h
  -- the side
  have hside : (up = true → 1 < Real.exp (-(q * yv)) / (1 + xv / yv)) ∧
      (up = false → Real.exp (-(q * yv)) / (1 + xv / yv) < 1) := by
    have hA (hh : 0 < xv / yv * yv ∨ 32 * |xv / yv| ≤ |yv|) (hu : up = lt y zero) :
        (up = true → 1 < Real.exp (-(q * yv)) / (1 + xv / yv)) ∧
          (up = false → Real.exp (-(q * yv)) / (1 + xv / yv) < 1) :=
      ⟨fun h => (bA hh).2 (hyn.mp (hu ▸ h)), fun h => (bA hh).1 (lt_of_le_of_ne (not_lt.mp fun h' => by
        rw [hu, hyn.mpr h'] at h; cases h) hy0.symm)⟩
    by_cases hEG : E + 8 ≤ G
    · refine hA (Or.inr ?_) (by rw [hup, ite_eq_left hEG])
      calc 32 * |xv / yv| ≤ 2 ^ (5 : ℤ) * (2 : ℝ) ^ (-((G : ℤ) - 1)) := by
            rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]; gcongr
        _ = (2 : ℝ) ^ (5 + -((G : ℤ) - 1)) := by rw [zpow_add₀ two_ne_zero]
        _ ≤ (2 : ℝ) ^ ((expOf y).toInt - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ |yv| := yb1
    rw [ite_eq_right hEG] at hup
    by_cases hx1 : 0 < xv
    · refine hA (Or.inl (by rwa [div_mul_cancel₀ _ hy0])) ?_
      have : lt x zero = false := by
        rw [← Bool.not_eq_true, hxn]; exact not_lt.mpr hx1.le
      rw [hup, this]; simp
    have hGE : G + 8 ≤ E := by rcases hdom with (h | h) | h <;> [exact absurd h hx1; exact absurd h hEG; exact h]
    have hxneg : xv < 0 := lt_of_le_of_ne (not_lt.mp hx1) hx0
    have hdB : 16 * |yv| ≤ |xv / yv| := by
      calc 16 * |yv| ≤ 2 ^ (4 : ℤ) * (2 : ℝ) ^ (expOf y).toInt := by
            rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]; gcongr
        _ = (2 : ℝ) ^ (4 + (expOf y).toInt) := by rw [zpow_add₀ two_ne_zero]
        _ ≤ (2 : ℝ) ^ (-((G : ℤ) + 1)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ |xv / yv| := hu2
    rw [hxn.mpr hxneg] at hup
    refine ⟨fun h => (bB hdB).2 ?_, fun h => (bB hdB).1 ?_⟩
    · have : ¬ yv < 0 := fun h' => by rw [hup, hyn.mpr h'] at h; cases h
      exact div_neg_of_neg_of_pos hxneg (lt_of_le_of_ne (not_lt.mp this) hy0.symm)
    · refine div_pos_of_neg_of_neg hxneg (hyn.mp ?_)
      rw [hup] at h; cases c : lt y zero <;> simp [c] at h ⊢
  refine firstSome?_eq (fun P hP r hr => ?_) 2 _ (by omega) r h
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨l, hl, hl1, -⟩ := divFloor_abs hxa hya hyp.ne' P
  obtain ⟨u, hu, hu1, -⟩ := divCeiling_abs hxa hya hyp.ne' P
  refine nearSigned?_eq (c := |xv| / |yv|) (F := yv / (xv + yv) * Real.exp (-(q * yv)))
    ⟨l, u, hl, hu, hl1, hu1⟩ hP (fun hb => ?_) (fun hb => ?_) ?_ hr
  · rw [h8, hFe]; exact ⟨hside.1 hb, b2⟩
  · rw [h8, hFe]; exact ⟨b1, hside.2 hb⟩
  · have key : xv / yv = (if (lt x zero != lt y zero) = true then -1 else 1) * (|xv| / |yv|) := by
      cases c1 : lt x zero <;> cases c2 : lt y zero
      · rw [abs_of_nonneg (not_lt.mp fun h => by rw [hxn.mpr h] at c1; cases c1),
          abs_of_nonneg (not_lt.mp fun h => by rw [hyn.mpr h] at c2; cases c2)]; simp
      · rw [abs_of_nonneg (not_lt.mp fun h => by rw [hxn.mpr h] at c1; cases c1), abs_of_neg (hyn.mp c2)]
        simp [div_neg]
      · rw [abs_of_neg (hxn.mp c1), abs_of_nonneg (not_lt.mp fun h => by rw [hyn.mpr h] at c2; cases c2)]
        simp [neg_div]
      · rw [abs_of_neg (hxn.mp c1), abs_of_neg (hyn.mp c2), neg_div_neg_eq]; simp
    rw [e, ← mul_assoc, ← key]
    field_simp

/-- **The near paths are correct.** -/
theorem genPochNear?_eq (hx0 : xv ≠ 0) (hy0 : yv ≠ 0) (hy1 : yv ≠ 1) (h : genPochNear? x y p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma (xv + yv) / Real.Gamma xv : ℝ) : EReal)) := by
  unfold genPochNear? at h
  split at h
  · next r' hr =>
    rw [Option.some.injEq] at h
    rw [← h]; exact genPochHuge?_eq hx hy hy0 hy1 hr
  split at h
  · next r' hr =>
    rw [Option.some.injEq] at h
    rw [← h]; exact genPochTinyX?_eq hx hy hx0 hy0 hr
  split at h
  · next r' hr =>
    rw [Option.some.injEq] at h
    rw [← h]; exact genPochTinyY?_eq hx hy hy0 hr
  · exact genPochTiny?_eq hx hy hx0 hy0 h

end

end Azurite.AzBigExpFloat
