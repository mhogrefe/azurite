/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Product
public import Azurite.AzComplexBigExpFloat.Equiv.Fused
public import Azurite.AzComplexBigExpFloat.Equiv.PowBase

@[expose] public section

/-!
# Correct rounding of the product of a list

`productPrecRound_eq`: for **all** lists the result is the correct rounding of `CSpec.product`, the product from left to right by `CSpec.mul`; for finite factors this is
the product in `ℂ` (`productPrecRound_eq_roundC`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- The product from left to right. -/
noncomputable def product : List CVal → CVal
  | [] => CVal.ofComplex 1
  | v :: l => l.foldl mul v

theorem foldl_mul_ofComplex (c : ℂ) (l : List ℂ) : (l.map CVal.ofComplex).foldl mul (CVal.ofComplex c) = CVal.ofComplex (c * l.prod) := by
  induction l generalizing c with
  | nil => simp
  | cons d l ih => rw [List.map_cons, List.foldl_cons, mul_ofComplex, ih, List.prod_cons, mul_assoc]

theorem product_ofComplex (l : List ℂ) : product (l.map CVal.ofComplex) = CVal.ofComplex l.prod := by
  cases l with
  | nil => rfl
  | cons c l => rw [List.map_cons, product, foldl_mul_ofComplex, List.prod_cons]

/-! ### Products with infinities and `NaN`s -/

/-- An infinity or undefined. -/
def Special (a : Option EReal) : Prop := a = none ∨ a = some ⊤ ∨ a = some ⊥

theorem special_or_coe (a : Option EReal) : Special a ∨ ∃ r : ℝ, a = some (r : EReal) := by
  cases a with
  | none => exact Or.inl (Or.inl rfl)
  | some a =>
    induction a using EReal.rec with
    | bot => exact Or.inl (Or.inr (Or.inr rfl))
    | top => exact Or.inl (Or.inr (Or.inl rfl))
    | coe r => exact Or.inr ⟨r, rfl⟩

theorem Special.mul {a : Option EReal} (h : Special a) (b : Option EReal) : Special (bind₂ Spec.mul a b) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  all_goals
    cases b with
    | none => exact Or.inl rfl
    | some b =>
      show Special (Spec.mul _ b)
      unfold Spec.mul Special
      split_ifs with h
      · exact Or.inl rfl
      · induction b using EReal.rec with
        | bot => simp
        | top => simp
        | coe r =>
          rcases lt_trichotomy r 0 with hr | rfl | hr
          · simp [EReal.top_mul_coe_of_neg hr, EReal.bot_mul_coe_of_neg hr]
          · simp at h
          · simp [EReal.top_mul_coe_of_pos hr, EReal.bot_mul_coe_of_pos hr]

theorem mul_comm_opt (a b : Option EReal) : bind₂ Spec.mul a b = bind₂ Spec.mul b a := by
  cases a <;> cases b <;> simp only [bind₂, Option.bind_some, Option.bind_none]
  unfold Spec.mul
  rw [_root_.mul_comm]
  congr 1
  exact propext or_comm

theorem Special.neg {a : Option EReal} (h : Special a) : Special (a.map fun x => -x) := by
  rcases h with rfl | rfl | rfl <;> simp [Special]

theorem Special.add {a : Option EReal} (h : Special a) (b : Option EReal) : Special (bind₂ Spec.add a b) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  all_goals
    rcases special_or_coe b with (rfl | rfl | rfl) | ⟨r, rfl⟩ <;>
      simp [bind₂, Special, Spec.add_top_top, Spec.add_bot_bot, Spec.add_top_bot, Spec.add_bot_top, Spec.add_top_coe, Spec.add_bot_coe]

theorem add_comm_opt (a b : Option EReal) : bind₂ Spec.add a b = bind₂ Spec.add b a := by
  cases a <;> cases b <;> simp only [bind₂, Option.bind_some, Option.bind_none]
  unfold Spec.add
  rw [_root_.add_comm]
  congr 1
  exact propext ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩

theorem mulRaw_eq (v w : CVal) : mulRaw v w = (bind₂ Spec.add (bind₂ Spec.mul v.1 w.1) ((bind₂ Spec.mul v.2 w.2).map fun x => -x),
    bind₂ Spec.add (bind₂ Spec.mul v.1 w.2) (bind₂ Spec.mul v.2 w.1)) := by
  unfold mulRaw
  rw [bind₂_add_neg]
  rcases v with ⟨_ | a, _ | b⟩ <;> rcases w with ⟨_ | c, _ | d⟩ <;> simp [bind₂, bind₄, Spec.mulSubMul, Spec.mulAddMul]

theorem isFin_iff (v : CVal) : IsFin v ↔ ¬ Special v.1 ∧ ¬ Special v.2 := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [Special, CVal.ofComplex]
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := (special_or_coe v.1).resolve_left h1
    obtain ⟨b, hb⟩ := (special_or_coe v.2).resolve_left h2
    exact ⟨⟨a, b⟩, Prod.ext ha hb⟩

theorem mulRaw_special {v : CVal} (hv : ¬ IsFin v) (w : CVal) : Special (mulRaw v w).1 ∧ Special (mulRaw v w).2 := by
  rw [mulRaw_eq]
  rw [isFin_iff, not_and_or, not_not, not_not] at hv
  rcases hv with h | h
  · exact ⟨(h.mul _).add _, (h.mul _).add _⟩
  · exact ⟨by rw [add_comm_opt]; exact (h.mul _).neg.add _, by dsimp only; rw [add_comm_opt]; exact (h.mul _).add _⟩

theorem mulRaw_comm (v w : CVal) : mulRaw v w = mulRaw w v := by
  rw [mulRaw_eq, mulRaw_eq, mul_comm_opt v.1, mul_comm_opt v.2, mul_comm_opt v.1, mul_comm_opt v.2, add_comm_opt (bind₂ Spec.mul w.2 v.1)]

theorem infReal_special (x : ℝ) : Special (infReal x) := by
  unfold infReal Special
  split_ifs <;> simp

theorem mul_special {v w : CVal} (h : ¬ IsFin v ∨ ¬ IsFin w) : Special (mul v w).1 ∧ Special (mul v w).2 := by
  have h1 : Special (mulRaw v w).1 ∧ Special (mulRaw v w).2 := by
    rcases h with h | h
    · exact mulRaw_special h w
    · rw [mulRaw_comm]; exact mulRaw_special h v
  unfold mul
  dsimp only
  split_ifs
  · exact ⟨infReal_special _, infReal_special _⟩
  · exact h1

/-! ### Only some signs matter -/

/-- `a`, `b`, `a − b` and `a + b` have the same signs. -/
def SameSigns (c d : ℂ) : Prop :=
  SignType.sign c.re = SignType.sign d.re ∧ SignType.sign c.im = SignType.sign d.im ∧ SignType.sign (c.re - c.im) = SignType.sign (d.re - d.im) ∧
    SignType.sign (c.re + c.im) = SignType.sign (d.re + d.im)

theorem infReal_congr {x y : ℝ} (h : SignType.sign x = SignType.sign y) : infReal x = infReal y := by
  unfold infReal
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy : y < 0 := sign_eq_neg_one_iff.mp (h ▸ sign_neg hx)
    rw [ite_eq_right hx.not_gt, ite_eq_left hx, ite_eq_right hy.not_gt, ite_eq_left hy]
  · rw [sign_zero] at h
    rw [sign_eq_zero_iff.mp h.symm]
  · have hy : 0 < y := sign_eq_one_iff.mp (h ▸ sign_pos hx)
    rw [ite_eq_left hx, ite_eq_left hy]

theorem mul_top_right (x : ℝ) : bind₂ Spec.mul (some (x : EReal)) (some ⊤) = infReal x := by
  show Spec.mul (x : EReal) ⊤ = _
  unfold Spec.mul infReal
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (by simp [hx.ne]), EReal.coe_mul_top_of_neg hx, ite_eq_right hx.not_gt, ite_eq_left hx]
  · simp
  · rw [ite_eq_right (by simp [hx.ne']), EReal.coe_mul_top_of_pos hx, ite_eq_left hx]

theorem mul_bot_right (x : ℝ) : bind₂ Spec.mul (some (x : EReal)) (some ⊥) = infReal (-x) := by
  show Spec.mul (x : EReal) ⊥ = _
  unfold Spec.mul infReal
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (by simp [hx.ne]), EReal.coe_mul_bot_of_neg hx, ite_eq_left (by linarith)]
  · simp
  · rw [ite_eq_right (by simp [hx.ne']), EReal.coe_mul_bot_of_pos hx, ite_eq_right (by linarith), ite_eq_left (by linarith)]

theorem mul_special_congr {x y : ℝ} (h : SignType.sign x = SignType.sign y) {a : Option EReal} (ha : Special a) :
    bind₂ Spec.mul (some (x : EReal)) a = bind₂ Spec.mul (some (y : EReal)) a := by
  rcases ha with rfl | rfl | rfl
  · rfl
  · rw [mul_top_right, mul_top_right, infReal_congr h]
  · rw [mul_bot_right, mul_bot_right, infReal_congr (x := -x) (y := -y) (by rw [Left.sign_neg, Left.sign_neg, h])]

theorem special_add_coe {a : Option EReal} (ha : Special a) (r : ℝ) : bind₂ Spec.add a (some (r : EReal)) = a := by
  rcases ha with rfl | rfl | rfl
  · rfl
  · exact Spec.add_top_coe r
  · exact Spec.add_bot_coe r

theorem mul_coe_opt (x y : ℝ) : bind₂ Spec.mul (some (x : EReal)) (some (y : EReal)) = some ((x * y : ℝ) : EReal) := Spec.mul_coe_coe x y

/-- The formula for a product with a value that is not finite. -/
theorem mulRaw_congr {c d : ℂ} (h : SameSigns c d) {v : CVal} (hv : ¬ IsFin v) : mulRaw (CVal.ofComplex c) v = mulRaw (CVal.ofComplex d) v := by
  obtain ⟨h1, h2, -, -⟩ := h
  rw [mulRaw_eq, mulRaw_eq]
  obtain ⟨a, b⟩ := v
  rw [isFin_iff, not_and_or, not_not, not_not] at hv
  simp only [CVal.ofComplex] at hv ⊢
  have sp : ∀ (x : ℝ) {a : Option EReal}, Special a → Special (bind₂ Spec.mul (some (x : EReal)) a) := fun x a h => by
    rw [mul_comm_opt]; exact h.mul _
  rcases special_or_coe a with ha | ⟨r, rfl⟩
  · rcases special_or_coe b with hb | ⟨s, rfl⟩
    · rw [mul_special_congr h1 ha, mul_special_congr h2 hb, mul_special_congr h1 hb, mul_special_congr h2 ha]
    · rw [mul_coe_opt, mul_coe_opt, mul_coe_opt, mul_coe_opt, Option.map_some, Option.map_some, ← EReal.coe_neg, ← EReal.coe_neg,
        special_add_coe (sp _ ha), special_add_coe (sp _ ha), add_comm_opt (some _), add_comm_opt (some _), special_add_coe (sp _ ha),
        special_add_coe (sp _ ha), mul_special_congr h1 ha, mul_special_congr h2 ha]
  · have hb := hv.resolve_left (by simp [Special])
    rw [mul_coe_opt, mul_coe_opt, mul_coe_opt, mul_coe_opt, add_comm_opt (some _), add_comm_opt (some _), special_add_coe (sp _ hb).neg,
      special_add_coe (sp _ hb).neg, special_add_coe (sp _ hb), special_add_coe (sp _ hb), mul_special_congr h1 hb, mul_special_congr h2 hb]

theorem box_mem (a : Option EReal) : box a = 0 ∨ box a = 1 ∨ box a = -1 := by
  unfold box
  split_ifs <;> simp

open Classical in
theorem mul_congr {c d : ℂ} (h : SameSigns c d) {v : CVal} (hv : ¬ IsFin v) : mul (CVal.ofComplex c) v = mul (CVal.ofComplex d) v := by
  have h0 := mulRaw_congr h hv
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ∀ c : ℂ, mul (CVal.ofComplex c) v = if IsInf v ∧ mulRaw (CVal.ofComplex c) v = (none, none) then infMul (c * annexG v)
      else mulRaw (CVal.ofComplex c) v := fun c => by
    unfold mul
    have a1 : annexG (CVal.ofComplex c) = c := by unfold annexG; rw [ite_eq_right (not_isInf_ofComplex c), val_ofComplex]
    rw [a1]
    simp only [not_isInf_ofComplex, false_or]
    rfl
  rw [e, e, h0]
  split_ifs with hi
  · have hx : annexG v = ⟨box v.1, box v.2⟩ := by unfold annexG; rw [ite_eq_left hi.1]
    have n := fun x : ℝ => Left.sign_neg x
    have key : ∀ x y : ℝ, (x = 0 ∨ x = 1 ∨ x = -1) → (y = 0 ∨ y = 1 ∨ y = -1) →
        SignType.sign (c.re * x - c.im * y) = SignType.sign (d.re * x - d.im * y) := fun x y hx hy => by
      have e1 : ∀ c : ℂ, -c.re + c.im = -(c.re - c.im) := fun c => by ring
      have e2 : ∀ c : ℂ, -c.re - c.im = -(c.re + c.im) := fun c => by ring
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp only [mul_zero, mul_one, mul_neg, sub_zero, zero_sub, sub_neg_eq_add, zero_add, e1, e2, n, h1, h2, h3, h4]
    unfold infMul
    rw [hx]
    refine Prod.ext (infReal_congr ?_) (infReal_congr ?_)
    · rw [Complex.mul_re, Complex.mul_re]
      exact key _ _ (box_mem _) (box_mem _)
    · rw [Complex.mul_im, Complex.mul_im]
      have := key (box v.2) (-box v.1) (box_mem _) (by rcases box_mem v.1 with h | h | h <;> simp [h])
      simpa only [mul_neg, sub_neg_eq_add] using this
  · rfl

end CSpec

/-! ### The algorithm -/

theorem toVal_roundVal_special {a : Option EReal} (h : CSpec.Special a) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (roundVal p mode a).1.toVal = a ∧ (roundVal p mode a).2 = .eq := by
  rcases h with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [roundVal_top]; exact ⟨rfl, rfl⟩
  · rw [roundVal_bot]; exact ⟨rfl, rfl⟩

theorem toCVal_mul_special {z w : AzComplexBigExpFloat} (h : ¬ CSpec.IsFin (toCVal z) ∨ ¬ CSpec.IsFin (toCVal w)) :
    toCVal (mulPrecRound z w 2 2 .Nearest .Nearest).1 = CSpec.mul (toCVal z) (toCVal w) := by
  obtain ⟨h1, h2⟩ := CSpec.mul_special h
  rw [mulPrecRound_eq_liftC₂]
  exact Prod.ext (toVal_roundVal_special h1 2 .Nearest).1 (toVal_roundVal_special h2 2 .Nearest).1

theorem not_isFin_mul {v w : CVal} (h : ¬ CSpec.IsFin v ∨ ¬ CSpec.IsFin w) : ¬ CSpec.IsFin (CSpec.mul v w) := fun hf =>
  ((CSpec.isFin_iff _).mp hf).1 (CSpec.mul_special h).1

theorem mulLeft_spec {z : AzComplexBigExpFloat} (hz : ¬ CSpec.IsFin (toCVal z)) (l : List AzComplexBigExpFloat) :
    toCVal (mulLeft z l) = (l.map toCVal).foldl CSpec.mul (toCVal z) ∧
      (l ≠ [] → CSpec.Special (toCVal (mulLeft z l)).1 ∧ CSpec.Special (toCVal (mulLeft z l)).2) := by
  induction l generalizing z with
  | nil => exact ⟨rfl, fun h => absurd rfl h⟩
  | cons w l ih =>
    have e := toCVal_mul_special (w := w) (Or.inl hz)
    have h1 : ¬ CSpec.IsFin (toCVal (mulPrecRound z w 2 2 .Nearest .Nearest).1) := by rw [e]; exact not_isFin_mul (Or.inl hz)
    obtain ⟨h2, h3⟩ := ih h1
    have e2 : mulLeft z (w :: l) = mulLeft (mulPrecRound z w 2 2 .Nearest .Nearest).1 l := rfl
    rw [e2, List.map_cons, List.foldl_cons, ← e]
    refine ⟨h2, fun _ => ?_⟩
    by_cases hl : l = []
    · subst hl
      have h4 := CSpec.mul_special (w := toCVal w) (Or.inl hz)
      rw [← e] at h4
      exact h4
    · exact h3 hl

/-- A result whose parts are infinite or `NaN` needs no rounding. -/
theorem special_eq_roundCVal {z : AzComplexBigExpFloat} {v : CVal} (hz : toCVal z = v) (h : CSpec.Special v.1 ∧ CSpec.Special v.2) (pRe pIm : ℕ)
    [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) : (z, Ordering.eq, Ordering.eq) = roundCVal pRe pIm mRe mIm v := by
  subst hz
  have key : ∀ (x : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode), CSpec.Special x.toVal → (x, Ordering.eq) = roundVal p mode x.toVal :=
    fun x p _ mode h => by
      cases x with
      | nan => rfl
      | infinity s => cases s <;> simp
      | zero => simp [CSpec.Special] at h
      | finite s e q m hv => rw [toVal_of_isFinite (x := .finite s e q m hv) rfl] at h; simp [CSpec.Special] at h
  unfold roundCVal
  rw [show (toCVal z).1 = z.re.toVal from rfl, show (toCVal z).2 = z.im.toVal from rfl, ← key _ _ _ h.1, ← key _ _ _ h.2]
  rfl

theorem sign_cases (x : ℝ) : (x < 0 ∧ ¬ 0 < x ∧ x ≠ 0 ∧ SignType.sign x = -1) ∨ (¬ x < 0 ∧ ¬ 0 < x ∧ x = 0 ∧ SignType.sign x = 0) ∨
    (¬ x < 0 ∧ 0 < x ∧ x ≠ 0 ∧ SignType.sign x = 1) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact Or.inl ⟨h, h.not_gt, h.ne, sign_neg h⟩
  · exact Or.inr (Or.inl ⟨lt_irrefl _, lt_irrefl _, rfl, sign_zero⟩)
  · exact Or.inr (Or.inr ⟨h.not_gt, h, h.ne', sign_pos h⟩)

/-- The value of `signModelPart`. -/
noncomputable def modelReal (r : ℝ) (larger : Prop) [Decidable larger] : ℝ :=
  if r = 0 then 0 else if r < 0 then -(if larger then 2 else 1) else if larger then 2 else 1

theorem signModelPart_spec {x : AzBigExpFloat} {r : ℝ} (h0 : x.isZero = true ↔ r = 0) (h1 : x.isNegative = true ↔ r < 0) (b : Bool) :
    (signModelPart x b).toVal = some ((modelReal r (b = true) : ℝ) : EReal) := by
  unfold signModelPart modelReal
  dsimp only
  by_cases hz : r = 0
  · rw [ite_eq_left (h0.mpr hz), ite_eq_left hz, toVal_zero, EReal.coe_zero]
  rw [ite_eq_right (fun h => hz (h0.mp h)), ite_eq_right hz]
  have hy : (if b = true then AzBigExpFloat.two else .one).toVal = some (((if b = true then 2 else 1 : ℝ)) : EReal) := by
    split_ifs
    · exact toVal_two'
    · exact toVal_one'
  by_cases hn : r < 0
  · rw [ite_eq_left (h1.mpr hn), ite_eq_left hn]
    exact toVal_neg_of_coe hy
  · rw [ite_eq_right (fun h => hn (h1.mp h)), ite_eq_right hn]
    exact hy

open Classical in
theorem modelReal_signs (a b : ℝ) (P Q : Prop) [Decidable P] [Decidable Q] (hP : P ↔ 0 < (a - b) * (a + b)) (hQ : Q ↔ (a - b) * (a + b) < 0) :
    CSpec.SameSigns ⟨a, b⟩ ⟨modelReal a P, modelReal b Q⟩ := by
  unfold CSpec.SameSigns modelReal
  dsimp only
  have hP' : P ↔ (0 < a - b ∧ 0 < a + b) ∨ (a - b < 0 ∧ a + b < 0) := hP.trans mul_pos_iff
  have hQ' : Q ↔ (0 < a - b ∧ a + b < 0) ∨ (a - b < 0 ∧ 0 < a + b) := hQ.trans mul_neg_iff
  clear hP hQ
  have e1 : ∀ x : ℝ, (-1 : SignType) = SignType.sign x ↔ x < 0 := fun x => eq_comm.trans sign_eq_neg_one_iff
  have e2 : ∀ x : ℝ, (1 : SignType) = SignType.sign x ↔ 0 < x := fun x => eq_comm.trans sign_eq_one_iff
  have e3 : ∀ x : ℝ, (0 : SignType) = SignType.sign x ↔ x = 0 := fun x => eq_comm.trans sign_eq_zero_iff
  rcases sign_cases a with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases sign_cases b with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
    rcases sign_cases (a - b) with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩ <;>
    rcases sign_cases (a + b) with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ <;>
    first
    | (exfalso; linarith)
    | (rw [a4, b4, d4, s4]
       have p := propext hP'
       have q := propext hQ'
       simp only [d1, d2, s1, s2, and_true, and_false, or_false, or_true, and_self, or_self] at p q
       simp only [p, q, a1, a3, b1, b3, e1, e2, e3, ↓reduceIte]
       norm_num)

theorem signModel_spec {l : List AzComplexBigExpFloat} (hl : ∀ z ∈ l, z.isFinite = true) :
    (signModel l).isFinite = true ∧ CSpec.SameSigns (l.map toComplex).prod (toComplex (signModel l)) := by
  have h2 : ∀ z ∈ (⟨.one, .one⟩ : AzComplexBigExpFloat) :: l, z.isFinite = true := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact hl z hz
  set c := (l.map toComplex).prod with hc
  have e : (((⟨.one, .one⟩ : AzComplexBigExpFloat) :: l).map toComplex).prod = ⟨c.re - c.im, c.re + c.im⟩ := by
    rw [List.map_cons, List.prod_cons, ← hc, show toComplex ⟨.one, .one⟩ = ⟨1, 1⟩ from Complex.ext (fval_of_toVal_coe toVal_one') (fval_of_toVal_coe toVal_one')]
    apply Complex.ext
    · rw [Complex.mul_re]; ring
    · rw [Complex.mul_im]; ring
  have p1 := fun sn => finProductPart_eq sn hl (sparseTree_isFor (some 8) (Nat.log2 l.length + 1) l hl) 2 .Nearest
  have p2 := fun sn => finProductPart_eq sn h2 (sparseTree_isFor (some 8) (Nat.log2 ((⟨.one, .one⟩ : AzComplexBigExpFloat) :: l).length + 1) _ h2) 2 .Nearest
  rw [e] at p2
  have hv : ∀ b₁ b₂ : Bool, (b₁ = true ↔ 0 < (c.re - c.im) * (c.re + c.im)) → (b₂ = true ↔ (c.re - c.im) * (c.re + c.im) < 0) →
      signModel l = ⟨signModelPart (roundVal 2 .Nearest (some ((c.re : ℝ) : EReal))).1 b₁, signModelPart (roundVal 2 .Nearest (some ((c.im : ℝ) : EReal))).1 b₂⟩ →
      (signModel l).isFinite = true ∧ CSpec.SameSigns c (toComplex (signModel l)) := fun b₁ b₂ h1 h2 h => by
    have v1 := signModelPart_spec (isZero_two c.re) (isNegative_two c.re) b₁
    have v2 := signModelPart_spec (isZero_two c.im) (isNegative_two c.im) b₂
    rw [h]
    refine ⟨(isFinite_iff _).mpr ⟨isFinite_of_toVal_coe v1, isFinite_of_toVal_coe v2⟩, ?_⟩
    rw [show toComplex _ = (⟨modelReal c.re (b₁ = true), modelReal c.im (b₂ = true)⟩ : ℂ) from Complex.ext (fval_of_toVal_coe v1) (fval_of_toVal_coe v2)]
    exact modelReal_signs c.re c.im _ _ h1 h2
  have key : ∀ d s : ℝ, let D := (roundVal 2 .Nearest (some (d : EReal))).1; let S := (roundVal 2 .Nearest (some (s : EReal))).1
      ((!D.isZero && !S.isZero && D.isNegative == S.isNegative) = true ↔ 0 < d * s) ∧
        ((!D.isZero && !S.isZero && D.isNegative != S.isNegative) = true ↔ d * s < 0) := fun d s => by
    have z := fun x : ℝ => (Bool.eq_iff_iff.mpr ((isZero_two x).trans decide_eq_true_iff.symm) :
      (roundVal 2 .Nearest (some (x : EReal))).1.isZero = decide (x = 0))
    have n := fun x : ℝ => (Bool.eq_iff_iff.mpr ((isNegative_two x).trans decide_eq_true_iff.symm) :
      (roundVal 2 .Nearest (some (x : EReal))).1.isNegative = decide (x < 0))
    dsimp only
    rw [z, z, n, n]
    rcases sign_cases d with ⟨d1, d2, d3, -⟩ | ⟨d1, d2, d3, -⟩ | ⟨d1, d2, d3, -⟩ <;>
      rcases sign_cases s with ⟨s1, s2, s3, -⟩ | ⟨s1, s2, s3, -⟩ | ⟨s1, s2, s3, -⟩ <;>
      rw [mul_pos_iff, mul_neg_iff] <;> simp [d1, d2, d3, s1, s2, s3]
  obtain ⟨k1, k2⟩ := key (c.re - c.im) (c.re + c.im)
  refine hv _ _ k1 k2 ?_
  unfold signModel sparseProd
  dsimp only
  rw [p1 false, p1 true, p2 false, p2 true]
  rfl

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **The product is correctly rounded** for finite factors. -/
theorem productPrecRound_eq_roundC {xs : List AzComplexBigExpFloat} (h : ∀ x ∈ xs, x.isFinite = true) :
    productPrecRound xs pRe pIm mRe mIm = roundC pRe pIm mRe mIm (xs.map toComplex).prod := by
  have hz := sparseTree_isFor (some 8) (Nat.log2 xs.length + 1) xs h
  unfold productPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_left (List.all_eq_true.mpr h)]
  dsimp only
  unfold sparseProd
  rw [finProductPart_eq false h hz, finProductPart_eq true h hz, roundC_eq]
  rfl

theorem map_toCVal_of_finite {l : List AzComplexBigExpFloat} (h : ∀ x ∈ l, x.isFinite = true) : l.map toCVal = (l.map toComplex).map CVal.ofComplex := by
  rw [List.map_map]
  exact List.map_congr_left fun x hx => toCVal_of_isFinite (h x hx)

/-- **The product of a list**, for all factors. -/
theorem productPrecRound_eq (xs : List AzComplexBigExpFloat) : productPrecRound xs pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.product (xs.map toCVal)) := by
  by_cases h : ∀ x ∈ xs, x.isFinite = true
  · rw [productPrecRound_eq_roundC _ _ _ _ h, map_toCVal_of_finite h, CSpec.product_ofComplex, roundC]
  have hd : ∃ x l, xs.dropWhile (·.isFinite) = x :: l ∧ x.isFinite = false := by
    cases hx : xs.dropWhile (·.isFinite) with
    | nil =>
      refine absurd (fun z hz => ?_) h
      have := List.takeWhile_append_dropWhile (p := fun z : AzComplexBigExpFloat => z.isFinite) (l := xs)
      rw [hx, List.append_nil] at this
      rw [← this] at hz
      exact List.all_eq_true.mp (List.all_takeWhile (p := fun z : AzComplexBigExpFloat => z.isFinite) (l := xs)) z hz
    | cons x l =>
      have := List.head_dropWhile_not (fun z : AzComplexBigExpFloat => z.isFinite) (l := xs) (by rw [hx]; simp)
      exact ⟨x, l, rfl, by simpa [hx] using this⟩
  obtain ⟨x, l, hx, hxf⟩ := hd
  have hxf' : ¬ CSpec.IsFin (toCVal x) := by rw [isFin_toCVal, hxf]; exact Bool.false_ne_true
  have hsplit := List.takeWhile_append_dropWhile (p := (·.isFinite)) (l := xs)
  have ht : ∀ z ∈ xs.takeWhile (·.isFinite), z.isFinite = true := fun z hz =>
    List.all_eq_true.mp (List.all_takeWhile (p := (·.isFinite)) (l := xs)) z hz
  unfold productPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right (fun h' => h (List.all_eq_true.mp h'))]
  rw [hx] at hsplit ⊢
  generalize xs.takeWhile (·.isFinite) = t at hsplit ht
  subst hsplit
  cases t with
  | nil =>
    rw [List.nil_append]
    cases l with
    | nil =>
      dsimp only
      rw [setPrecRound_eq_liftE, setPrecRound_eq_liftE]
      have key : ∀ (x : AzBigExpFloat) (p : ℕ) [NeZero p] (m : RoundingMode), liftE id x p m = roundVal p m x.toVal := fun x p _ m => by
        unfold liftE liftVal
        cases x.toVal <;> rfl
      rw [key, key]
      rfl
    | cons y l =>
      obtain ⟨h1, h2⟩ := mulLeft_spec hxf' (y :: l)
      exact special_eq_roundCVal h1 (by rw [← h1]; exact h2 (by simp)) _ _ _ _
  | cons z t =>
    obtain ⟨m1, m2⟩ := signModel_spec ht
    have e : CSpec.product ((z :: t ++ x :: l).map toCVal) = (l.map toCVal).foldl CSpec.mul (CSpec.mul (toCVal (signModel (z :: t))) (toCVal x)) := by
      rw [List.map_append, map_toCVal_of_finite ht, List.map_cons, List.map_cons, List.cons_append, CSpec.product, List.foldl_append,
        CSpec.foldl_mul_ofComplex, List.map_cons, List.foldl_cons, toCVal_of_isFinite m1, ← CSpec.mul_congr m2 hxf', List.map_cons, List.prod_cons]
    have e1 := toCVal_mul_special (z := signModel (z :: t)) (w := x) (Or.inr hxf')
    obtain ⟨h1, h2⟩ := mulLeft_spec (z := (mulPrecRound (signModel (z :: t)) x 2 2 .Nearest .Nearest).1)
      (by rw [e1]; exact not_isFin_mul (Or.inr hxf')) l
    rw [e, ← e1, ← h1]
    have hm : ∀ s : AzComplexBigExpFloat, mulLeft s (x :: l) = mulLeft (mulPrecRound s x 2 2 .Nearest .Nearest).1 l := fun s => rfl
    show (mulLeft (signModel (z :: t)) (x :: l), Ordering.eq, Ordering.eq) = _
    rw [hm]
    refine special_eq_roundCVal rfl ?_ _ _ _ _
    by_cases hl : l = []
    · subst hl
      have h4 := CSpec.mul_special (v := toCVal (signModel (z :: t))) (Or.inr hxf')
      rw [← e1] at h4
      exact h4
    · exact h2 hl

end

end Azurite.AzComplexBigExpFloat
