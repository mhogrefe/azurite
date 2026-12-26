/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Pow
public import Azurite.AzComplexBigExpFloat.Equiv.Ln
public import Azurite.AzComplexBigExpFloat.Equiv.Polar

@[expose] public section

/-!
# The specification of `z ^ w`, and its direction

`CSpec.pow` is the rule `e^(uL − vθ) (cos (uθ + vL) + i sin (uθ + vL))` in extended real numbers, where a product with a zero
factor is `0`.  This file has the arithmetic of kinds (`clsE_mulZ`, `sumClsE_add`), the correctness of the finite powers
(`powFinitePart_eq`), and that `powDirPart` has the signs of the cosine and sine if the angle is finite
(`powDirPart_spec`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- The product, with `0` for a zero factor even if the other factor is infinite or undefined. -/
noncomputable def mulZ (a b : Option EReal) : Option EReal :=
  if a = some 0 ∨ b = some 0 then some 0 else bind₂ Spec.mul a b

/-- `e^(uL − vθ) (cos φ + i sin φ)` with `φ = uθ + vL`. -/
noncomputable def powRule (L θ u v : Option EReal) : CVal :=
  fromPolar ((bind₂ Spec.sub (mulZ u L) (mulZ v θ)).bind Spec.exp)
    (angle none (bind₂ Spec.add (mulZ u θ) (mulZ v L)))

open Classical in
/-- The argument, `π` for a zero if `zn`. -/
noncomputable def powArg (zn : Bool) (z : CVal) : Option EReal :=
  if zn = true ∧ z = CVal.ofComplex 0 then some ((Real.pi : ℝ) : EReal) else bind₂ Spec.atan2 z.2 z.1

/-- The rule for `z ^ w`, with the argument `π` for a zero if `zn`. -/
noncomputable def powRuleAt (zn : Bool) (z w : CVal) : CVal := powRule (lnAbs false z) (powArg zn z) w.1 w.2

open Classical in
/-- `z ^ w`: the rule, but undefined for `z = 0` and a negative real part of `w`. -/
noncomputable def pow (z w : CVal) : CVal :=
  if z = CVal.ofComplex 0 ∧ ∃ a, w.1 = some a ∧ a < 0 then (none, none) else powRuleAt false z w

/-- A part of a value. -/
def part (sn : Bool) (v : CVal) : Option EReal := if sn then v.2 else v.1

end CSpec

/-! ### Kinds -/

open Classical in
/-- The kind of an extended real number that may be undefined. -/
noncomputable def clsE : Option EReal → Cls
  | none => .nan
  | some a => if a = ⊤ then .inf true else if a = ⊥ then .inf false else if a = 0 then .zero else .fin (decide (0 < a))

open Classical in
/-- The kind without the sign of a finite number. -/
noncomputable def sumClsE : Option EReal → SumCls
  | none => .nan
  | some a => if a = ⊤ then .inf true else if a = ⊥ then .inf false else .fin

theorem clsE_top : clsE (some ⊤) = .inf true := by simp [clsE]
theorem clsE_bot : clsE (some ⊥) = .inf false := by simp [clsE]
theorem clsE_zero : clsE (some 0) = .zero := by simp [clsE]
theorem clsE_pos {r : ℝ} (h : 0 < r) : clsE (some (r : EReal)) = .fin true := by simp [clsE, h, h.ne']
theorem clsE_neg' {r : ℝ} (h : r < 0) : clsE (some (r : EReal)) = .fin false := by simp [clsE, h.ne, h.le]
theorem sumClsE_top : sumClsE (some ⊤) = .inf true := by simp [sumClsE]
theorem sumClsE_bot : sumClsE (some ⊥) = .inf false := by simp [sumClsE]
theorem sumClsE_coe (r : ℝ) : sumClsE (some (r : EReal)) = .fin := by simp [sumClsE]

/-- The six kinds of values. -/
theorem kind_cases {P : Option EReal → Prop} (h1 : P none) (h2 : P (some ⊤)) (h3 : P (some ⊥)) (h4 : P (some 0))
    (h5 : ∀ r : ℝ, 0 < r → P (some (r : EReal))) (h6 : ∀ r : ℝ, r < 0 → P (some (r : EReal))) : ∀ x, P x
  | none => h1
  | some x => by
    induction x with
    | top => exact h2
    | bot => exact h3
    | coe r =>
      rcases lt_trichotomy r 0 with h | rfl | h
      · exact h6 r h
      · exact h4
      · exact h5 r h

theorem cls_eq (x : AzBigExpFloat) : cls x = clsE x.toVal := by
  cases x with
  | nan => rfl
  | infinity s => cases s <;> simp [cls, clsE]
  | zero => rw [toVal_zero, clsE_zero]; rfl
  | finite s e q m hv =>
    rw [toVal_finite]
    cases s
    · rw [clsE_neg' (by rw [finiteVal_false]; linarith [finiteVal_true_pos e hv])]; rfl
    · rw [clsE_pos (finiteVal_true_pos e hv)]; rfl

theorem cls_roundVal (v : Option EReal) : cls (roundVal 2 .Nearest v).1 = clsE v := by
  rw [cls_eq]
  have key : ∀ r : ℝ, ∃ w : ℝ, (roundVal 2 .Nearest (some (r : EReal))).1.toVal = some (w : EReal) ∧
      |w - r| ≤ |r| / 2 := fun r => by
    obtain ⟨w, hw, h⟩ := roundVal_nearest_abs 2 r
    exact ⟨w, hw, by linarith⟩
  induction v using kind_cases with
  | h1 => rfl
  | h2 => rw [show (some ⊤ : Option EReal) = some (if true then ⊤ else ⊥) from rfl, roundVal_inf]; rfl
  | h3 => rw [show (some ⊥ : Option EReal) = some (if false then ⊤ else ⊥) from rfl, roundVal_inf]; rfl
  | h4 => rw [roundVal_zero]; rfl
  | h5 r h =>
    obtain ⟨w, hw, h1⟩ := key r
    rw [hw, clsE_pos h, clsE_pos (by rw [abs_of_pos h] at h1; linarith [(abs_le.mp h1).1])]
  | h6 r h =>
    obtain ⟨w, hw, h1⟩ := key r
    rw [hw, clsE_neg' h, clsE_neg' (by rw [abs_of_neg h] at h1; linarith [(abs_le.mp h1).2])]

namespace CSpec

theorem mulZ_coe (x y : ℝ) : mulZ (some (x : EReal)) (some (y : EReal)) = some ((x * y : ℝ) : EReal) := by
  unfold mulZ
  split_ifs with h
  · simp only [Option.some.injEq, EReal.coe_eq_zero] at h
    rcases h with rfl | rfl <;> simp
  · exact Spec.mul_coe_coe x y

theorem mulZ_zero_left (b : Option EReal) : mulZ (some 0) b = some 0 := by simp [mulZ]
theorem mulZ_zero_right (a : Option EReal) : mulZ a (some 0) = some 0 := by simp [mulZ]

end CSpec

open CSpec in
theorem clsE_mulZ (a b : Option EReal) : clsE (mulZ a b) = (clsE a).mul (clsE b) := by
  have e1 : ∀ s : Bool, ∀ r : ℝ, r ≠ 0 → mulZ (some (if s then ⊤ else ⊥)) (some (r : EReal))
      = some (if (s == decide (0 < r)) then ⊤ else ⊥) := fun s r hr => by
    unfold mulZ
    rw [ite_eq_right (by cases s <;> simp [EReal.top_ne_zero, EReal.bot_ne_zero, hr])]
    exact Spec.mul_inf_coe s r hr
  have e2 : ∀ s : Bool, ∀ r : ℝ, r ≠ 0 → mulZ (some (r : EReal)) (some (if s then ⊤ else ⊥))
      = some (if (decide (0 < r) == s) then ⊤ else ⊥) := fun s r hr => by
    unfold mulZ
    rw [ite_eq_right (by cases s <;> simp [EReal.top_ne_zero, EReal.bot_ne_zero, hr])]
    exact Spec.mul_coe_inf r hr s
  have t1 := fun r hr => e1 true r hr
  have t2 := fun r hr => e1 false r hr
  have t3 := fun r hr => e2 true r hr
  have t4 := fun r hr => e2 false r hr
  simp only [↓reduceIte, Bool.false_eq_true] at t1 t2 t3 t4
  have ii : ∀ x y : EReal, x = ⊤ ∨ x = ⊥ → y = ⊤ ∨ y = ⊥ → mulZ (some x) (some y) = some (x * y) := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [mulZ, bind₂, Spec.mul]
  induction a using kind_cases with
  | h4 => rw [mulZ_zero_left, clsE_zero]; cases clsE b <;> rfl
  | h1 =>
    induction b using kind_cases with
    | h4 => rw [mulZ_zero_right, clsE_zero]; rfl
    | h1 => simp [mulZ, bind₂, clsE, Cls.mul]
    | h2 => simp [mulZ, bind₂, clsE, Cls.mul]
    | h3 => simp [mulZ, bind₂, clsE, Cls.mul]
    | h5 r h => rw [clsE_pos h]; simp [mulZ, bind₂, clsE, Cls.mul, h.ne']
    | h6 r h => rw [clsE_neg' h]; simp [mulZ, bind₂, clsE, Cls.mul, h.ne]
  | h2 =>
    induction b using kind_cases with
    | h4 => rw [mulZ_zero_right, clsE_zero, clsE_top]; rfl
    | h1 => simp [mulZ, bind₂, clsE, Cls.mul]
    | h2 => rw [ii _ _ (by simp) (by simp), EReal.top_mul_top, clsE_top]; rfl
    | h3 => rw [ii _ _ (by simp) (by simp), EReal.top_mul_bot, clsE_top, clsE_bot]; rfl
    | h5 r h => rw [t1 r h.ne', clsE_top, clsE_pos h]; simp [h, clsE_top, Cls.mul]
    | h6 r h => rw [t1 r h.ne, clsE_top, clsE_neg' h]; simp [h.not_gt, clsE_bot, Cls.mul]
  | h3 =>
    induction b using kind_cases with
    | h4 => rw [mulZ_zero_right, clsE_zero, clsE_bot]; rfl
    | h1 => simp [mulZ, bind₂, clsE, Cls.mul]
    | h2 => rw [ii _ _ (by simp) (by simp), EReal.bot_mul_top, clsE_top, clsE_bot]; rfl
    | h3 => rw [ii _ _ (by simp) (by simp), EReal.bot_mul_bot, clsE_top, clsE_bot]; rfl
    | h5 r h => rw [t2 r h.ne', clsE_bot, clsE_pos h]; simp [h, clsE_bot, Cls.mul]
    | h6 r h => rw [t2 r h.ne, clsE_bot, clsE_neg' h]; simp [h.le, clsE_top, Cls.mul]
  | h5 x hx =>
    induction b using kind_cases with
    | h4 => rw [mulZ_zero_right, clsE_zero, clsE_pos hx]; rfl
    | h1 => rw [clsE_pos hx]; simp [mulZ, bind₂, clsE, Cls.mul, hx.ne']
    | h2 => rw [t3 x hx.ne', clsE_top, clsE_pos hx]; simp [hx, clsE_top, Cls.mul]
    | h3 => rw [t4 x hx.ne', clsE_bot, clsE_pos hx]; simp [hx, clsE_bot, Cls.mul]
    | h5 r h => rw [mulZ_coe, clsE_pos h, clsE_pos hx, clsE_pos (mul_pos hx h)]; rfl
    | h6 r h => rw [mulZ_coe, clsE_neg' h, clsE_pos hx, clsE_neg' (mul_neg_of_pos_of_neg hx h)]; rfl
  | h6 x hx =>
    induction b using kind_cases with
    | h4 => rw [mulZ_zero_right, clsE_zero, clsE_neg' hx]; rfl
    | h1 => rw [clsE_neg' hx]; simp [mulZ, bind₂, clsE, Cls.mul, hx.ne]
    | h2 => rw [t3 x hx.ne, clsE_top, clsE_neg' hx]; simp [hx.not_gt, clsE_bot, Cls.mul]
    | h3 => rw [t4 x hx.ne, clsE_bot, clsE_neg' hx]; simp [hx.le, clsE_top, Cls.mul]
    | h5 r h => rw [mulZ_coe, clsE_pos h, clsE_neg' hx, clsE_neg' (mul_neg_of_neg_of_pos hx h)]; rfl
    | h6 r h => rw [mulZ_coe, clsE_neg' h, clsE_neg' hx, clsE_pos (mul_pos_of_neg_of_neg hx h)]; rfl

theorem clsE_map_neg (a : Option EReal) : clsE (a.map fun x => -x) = (clsE a).neg := by
  induction a using kind_cases with
  | h1 => rfl
  | h2 => simp [clsE, Cls.neg]
  | h3 => simp [clsE, Cls.neg]
  | h4 => simp [clsE, Cls.neg]
  | h5 r h =>
    rw [Option.map_some, ← EReal.coe_neg, clsE_pos h, clsE_neg' (neg_neg_of_pos h)]; rfl
  | h6 r h =>
    rw [Option.map_some, ← EReal.coe_neg, clsE_neg' h, clsE_pos (neg_pos.mpr h)]; rfl

open CSpec in
theorem bind₂_sub (a b : Option EReal) : bind₂ Spec.sub a b = bind₂ Spec.add a (b.map fun x => -x) := by
  cases a <;> cases b <;> rfl

open CSpec in
theorem sumClsE_add (a b : Option EReal) : sumClsE (bind₂ Spec.add a b) = (clsE a).add (clsE b) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => cases h : clsE (some a) <;> rfl
    | some b =>
      show sumClsE (Spec.add a b) = _
      induction a with
      | top =>
        rw [clsE_top]
        induction b with
        | top => simp [Spec.add, sumClsE, clsE_top, Cls.add]
        | bot => simp [Spec.add, sumClsE, clsE_bot, Cls.add]
        | coe y =>
          rcases lt_trichotomy y 0 with h | rfl | h
          · rw [clsE_neg' h]; simp [Spec.add, sumClsE, Cls.add]
          · rw [EReal.coe_zero, clsE_zero]; simp [Spec.add, sumClsE, Cls.add]
          · rw [clsE_pos h]; simp [Spec.add, sumClsE, Cls.add]
      | bot =>
        rw [clsE_bot]
        induction b with
        | top => simp [Spec.add, sumClsE, clsE_top, Cls.add]
        | bot => simp [Spec.add, sumClsE, clsE_bot, Cls.add]
        | coe y =>
          rcases lt_trichotomy y 0 with h | rfl | h
          · rw [clsE_neg' h]; simp [Spec.add, sumClsE, Cls.add]
          · rw [EReal.coe_zero, clsE_zero]; simp [Spec.add, sumClsE, Cls.add]
          · rw [clsE_pos h]; simp [Spec.add, sumClsE, Cls.add]
      | coe x =>
        have hx : clsE (some (x : EReal)) = .zero ∨ ∃ s, clsE (some (x : EReal)) = .fin s := by
          rcases lt_trichotomy x 0 with h | rfl | h
          · exact Or.inr ⟨_, clsE_neg' h⟩
          · exact Or.inl clsE_zero
          · exact Or.inr ⟨_, clsE_pos h⟩
        induction b with
        | top =>
          rw [clsE_top]
          rcases hx with h | ⟨s, h⟩ <;> rw [h] <;> simp [Spec.add, sumClsE, Cls.add]
        | bot =>
          rw [clsE_bot]
          rcases hx with h | ⟨s, h⟩ <;> rw [h] <;> simp [Spec.add, sumClsE, Cls.add]
        | coe y =>
          rw [Spec.add_coe_coe, sumClsE_coe]
          have hy : clsE (some (y : EReal)) = .zero ∨ ∃ s, clsE (some (y : EReal)) = .fin s := by
            rcases lt_trichotomy y 0 with h | rfl | h
            · exact Or.inr ⟨_, clsE_neg' h⟩
            · exact Or.inl clsE_zero
            · exact Or.inr ⟨_, clsE_pos h⟩
          rcases hx with h | ⟨s, h⟩ <;> rcases hy with h' | ⟨t, h'⟩ <;> rw [h, h'] <;> rfl

/-- The kinds that make the angle undefined whenever the modulus is finite. -/
theorem kinds_not_fin : ∀ L θ u v : Cls, ¬(L = .zero ∧ θ = .zero) → ¬(u = .zero ∧ v = .zero) →
    (L = .nan → θ = .nan) → (∀ s, θ ≠ .inf s) →
    ((L = .nan ∨ ∃ s, L = .inf s) ∨ (u = .nan ∨ ∃ s, u = .inf s) ∨ (v = .nan ∨ ∃ s, v = .inf s)) →
    (u.mul L).add (v.mul θ).neg = .fin → (u.mul θ).add (v.mul L) ≠ .fin := by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) (_ | _ | _ | _) (_ | _ | _ | _) <;>
    simp_all [Cls.mul, Cls.add, Cls.neg] <;> (intro h; split_ifs at h)

theorem mul_finite : ∀ a b : Cls, (a.mul b = .zero ∨ ∃ s, a.mul b = .fin s) → a ≠ .zero → b ≠ .zero →
    (∃ s, a = .fin s) ∧ ∃ s, b = .fin s := by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [Cls.mul]

/-! ### Values of finite sums and products -/

/-- The value, `0` for an infinite or undefined one. -/
noncomputable def realOf (a : Option EReal) : ℝ := (a.getD 0).toReal

@[simp] theorem realOf_coe (r : ℝ) : realOf (some (r : EReal)) = r := rfl
@[simp] theorem realOf_zero : realOf (some 0) = 0 := rfl

theorem eq_coe_of_sumClsE {a : Option EReal} (h : sumClsE a = .fin) : a = some ((realOf a : ℝ) : EReal) := by
  cases a with
  | none => simp [sumClsE] at h
  | some a =>
    induction a with
    | top => simp [sumClsE] at h
    | bot => simp [sumClsE] at h
    | coe r => rfl

open CSpec in
theorem add_fin {a b : Option EReal} (h : sumClsE (bind₂ Spec.add a b) = .fin) :
    ∃ x y : ℝ, a = some (x : EReal) ∧ b = some (y : EReal) ∧ bind₂ Spec.add a b = some ((x + y : ℝ) : EReal) := by
  cases a with
  | none => simp [bind₂, sumClsE] at h
  | some a =>
    cases b with
    | none => simp [bind₂, sumClsE] at h
    | some b =>
      induction a <;> induction b <;> first
        | exact ⟨_, _, rfl, rfl, Spec.add_coe_coe _ _⟩
        | (exfalso; simp [bind₂, Spec.add, sumClsE] at h)

open CSpec in
theorem mulZ_fin {a b : Option EReal} {x : ℝ} (h : mulZ a b = some (x : EReal)) : x = realOf a * realOf b := by
  have hc := clsE_mulZ a b
  rw [h] at hc
  have hx : clsE (some (x : EReal)) = .zero ∨ ∃ s, clsE (some (x : EReal)) = .fin s := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inr ⟨_, clsE_neg' h⟩
    · exact Or.inl clsE_zero
    · exact Or.inr ⟨_, clsE_pos h⟩
  by_cases h0 : a = some 0 ∨ b = some 0
  · have : mulZ a b = some 0 := by unfold mulZ; rw [ite_eq_left h0]
    rw [this, Option.some.injEq, eq_comm, EReal.coe_eq_zero] at h
    rcases h0 with rfl | rfl <;> simp [h]
  · rw [not_or] at h0
    have k : ∀ c : Option EReal, c ≠ some 0 → (∃ r : ℝ, c = some (r : EReal)) ∨ clsE c = .nan ∨ ∃ s, clsE c = .inf s := by
      intro c hc0
      cases c with
      | none => exact Or.inr (Or.inl rfl)
      | some c =>
        induction c with
        | top => exact Or.inr (Or.inr ⟨_, clsE_top⟩)
        | bot => exact Or.inr (Or.inr ⟨_, clsE_bot⟩)
        | coe r => exact Or.inl ⟨r, rfl⟩
    have nz : ∀ c : Option EReal, c ≠ some 0 → clsE c ≠ .zero := by
      intro c hc0
      induction c using kind_cases with
      | h1 => simp [clsE]
      | h2 => rw [clsE_top]; simp
      | h3 => rw [clsE_bot]; simp
      | h4 => exact absurd rfl hc0
      | h5 r h => rw [clsE_pos h]; simp
      | h6 r h => rw [clsE_neg' h]; simp
    obtain ⟨⟨s, ha⟩, t, hb⟩ := mul_finite _ _ (by rw [← hc]; exact hx) (nz a h0.1) (nz b h0.2)
    rcases k a h0.1 with ⟨r, rfl⟩ | h' | ⟨_, h'⟩
    · rcases k b h0.2 with ⟨t, rfl⟩ | h' | ⟨_, h'⟩
      · rw [mulZ_coe, Option.some.injEq, EReal.coe_eq_coe_iff] at h
        simpa using h.symm
      · rw [h'] at hb; exact absurd hb (by simp)
      · rw [h'] at hb; exact absurd hb (by simp)
    · rw [h'] at ha; exact absurd ha (by simp)
    · rw [h'] at ha; exact absurd ha (by simp)

/-! ### Finite powers -/

/-- The parts of a power. -/
theorem partOf_cpow (sn : Bool) {c : ℂ} (hc : c ≠ 0) (u v : ℝ) : partOf sn (c ^ (⟨u, v⟩ : ℂ))
    = Real.exp (u * Real.log ‖c‖ - v * Complex.arg c) * cosSin sn (u * Complex.arg c + v * Real.log ‖c‖) := by
  rw [Complex.cpow_def_of_ne_zero hc]
  have e : Complex.log c * (⟨u, v⟩ : ℂ)
      = ⟨u * Real.log ‖c‖ - v * Complex.arg c, u * Complex.arg c + v * Real.log ‖c‖⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.log_re, Complex.log_im]; ring
    · simp only [Complex.mul_im, Complex.log_re, Complex.log_im]; ring
  rw [e]
  unfold partOf cosSin
  cases sn
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.exp_re]
  · simp only [↓reduceIte, Complex.exp_im]

theorem isNormal_or_of_ne_zero {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    z.re.isNormal = true ∨ z.im.isNormal = true := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hz
  by_contra hc
  rw [not_or] at hc
  have k : ∀ {x : AzBigExpFloat}, x.isFinite = true → ¬ x.isNormal = true → fval x = 0 := fun {x} hx hn => by
    cases x <;> simp [AzBigExpFloat.isFinite, AzBigExpFloat.isNormal] at hx hn; rfl
  exact h0 (Complex.ext (by simpa using k h1 hc.1) (by simpa using k h2 hc.2))

/-- **A part of a finite power is correctly rounded.** -/
theorem powFinitePart_eq (sn : Bool) {z w : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0)
    (hw : w.isFinite = true) (p : ℕ) [NeZero p] (mode : RoundingMode) : powFinitePart sn z w p mode
      = roundVal p mode (some ((partOf sn (toComplex z ^ toComplex w) : ℝ) : EReal)) := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hz
  obtain ⟨h3, h4⟩ := (isFinite_iff w).mp hw
  have k : ∀ {x : AzBigExpFloat}, x.isFinite = true → ¬ x.isNormal = true → fval x = 0 := fun {x} hx hn => by
    cases x <;> simp [AzBigExpFloat.isFinite, AzBigExpFloat.isNormal] at hx hn; rfl
  unfold powFinitePart
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left (isNormal_or_of_ne_zero hz h0), dite_eq_left h3]
  split_ifs with hv hu hsn
  · exact cpowNonrealPart_eq sn h1 h2 h3 hv _ p mode
  · rw [cpowRealPart_eq]
    congr 5
    · unfold cval toComplex; apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [k h4 hv]
  · have e : toComplex w = 0 := Complex.ext (by simpa using k h3 hu) (by simpa using k h4 hv)
    rw [e, Complex.cpow_zero, partOf, ite_eq_left hsn, Complex.one_im, EReal.coe_zero, roundVal_zero]
  · have e : toComplex w = 0 := Complex.ext (by simpa using k h3 hu) (by simpa using k h4 hv)
    rw [e, Complex.cpow_zero, partOf, ite_eq_right hsn, Complex.one_re, setPrecRound_eq_roundVal toVal_one']

/-! ### The rule at special operands -/

/-- A positive factor does not change the product of `+∞` or `NaN` and a cosine or sine. -/
theorem mulTrig_pos_mul {r : Option EReal} (hr : r = some ⊤ ∨ r = none) {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    CSpec.mulTrig r (ρ * c) = CSpec.mulTrig r c := by
  unfold CSpec.mulTrig
  by_cases hc : c = 0
  · rw [ite_eq_left (by rw [hc, mul_zero]), ite_eq_left hc]
  · rw [ite_eq_right (mul_ne_zero hρ.ne' hc), ite_eq_right hc]
    rcases hr with rfl | rfl
    · rcases lt_or_gt_of_ne hc with h | h
      · rw [Option.map_some, Option.map_some, EReal.top_mul_coe_of_neg h,
          EReal.top_mul_coe_of_neg (mul_neg_of_pos_of_neg hρ h)]
      · rw [Option.map_some, Option.map_some, EReal.top_mul_coe_of_pos h, EReal.top_mul_coe_of_pos (mul_pos hρ h)]
    · rfl

theorem realOf_toVal_of_isFinite {x : AzBigExpFloat} (h : x.isFinite = true) : realOf x.toVal = fval x := by
  rw [toVal_of_isFinite h]; rfl

theorem finiteOrZero_spec (x : AzBigExpFloat) :
    (finiteOrZero x).isFinite = true ∧ fval (finiteOrZero x) = realOf x.toVal := by
  unfold finiteOrZero
  split_ifs with h
  · exact ⟨h, (realOf_toVal_of_isFinite h).symm⟩
  · refine ⟨rfl, ?_⟩
    cases x with
    | nan => rfl
    | infinity s => cases s <;> rfl
    | zero => exact absurd rfl h
    | finite => exact absurd rfl h

theorem toComplex_eq_zero {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    toComplex z = 0 ↔ z.isZero = true := by
  rw [isZero_iff, toCVal_of_isFinite hz]
  exact ⟨fun h => by rw [h], fun h => CSpec.ofComplex_injective h⟩

theorem isFinite_of_isZero {z : AzComplexBigExpFloat} (hz : z.isZero = true) : z.isFinite = true := by
  unfold isZero at hz
  rw [decide_eq_true_eq] at hz
  unfold isFinite
  rw [hz.1, hz.2]
  rfl

theorem fval_unitOf (s : Bool) : (unitOf s).isFinite = true ∧ fval (unitOf s) = if s then 1 else -1 := by
  cases s
  · have := toVal_neg_of_coe toVal_one'
    exact ⟨isFinite_of_toVal_coe this, fval_of_toVal_coe this⟩
  · exact ⟨isFinite_of_toVal_coe toVal_one', fval_of_toVal_coe toVal_one'⟩

theorem toComplex_one : toComplex one = 1 := by
  apply Complex.ext
  · exact fval_of_toVal_coe toVal_one'
  · rfl

theorem arg_of_polar {c : ℂ} {ρ t : ℝ} (hρ : 0 < ρ) (h1 : -Real.pi < t) (h2 : t ≤ Real.pi)
    (hr : c.re = ρ * Real.cos t) (hi : c.im = ρ * Real.sin t) : Complex.arg c = t := by
  have e : c = ρ * (Complex.cos t + Complex.sin t * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [hr, hi, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [e, Complex.arg_mul_cos_add_sin_mul_I hρ ⟨h1, h2⟩]

/-- The arguments of `±1 ± i`. -/
theorem arg_diagonal : Complex.arg ⟨1, 1⟩ = Real.pi / 4 ∧ Complex.arg ⟨-1, 1⟩ = 3 * Real.pi / 4 ∧
    Complex.arg ⟨1, -1⟩ = -(Real.pi / 4) ∧ Complex.arg ⟨-1, -1⟩ = -(3 * Real.pi / 4) := by
  have hπ := Real.pi_pos
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * (√2 / 2) = 1 := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
  have e : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  refine ⟨arg_of_polar h2 (by linarith) (by linarith) ?_ ?_, arg_of_polar h2 (by linarith) (by linarith) ?_ ?_,
    arg_of_polar h2 (by linarith) (by linarith) ?_ ?_, arg_of_polar h2 (by linarith) (by linarith) ?_ ?_⟩ <;>
    simp only [e, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four, mul_neg, hs]

theorem atan2_bot_of_nonneg {y : ℝ} (h : 0 ≤ y) :
    Spec.atan2 (y : EReal) ⊥ = some ((Real.pi : ℝ) : EReal) := by
  simp [Spec.atan2, not_lt.mpr h]

theorem atan2_bot_of_neg {y : ℝ} (h : y < 0) :
    Spec.atan2 (y : EReal) ⊥ = some ((-Real.pi : ℝ) : EReal) := by
  simp [Spec.atan2, h]

theorem powArg_of_not_isZero (zn : Bool) {z : AzComplexBigExpFloat} (h : z.isZero = false) :
    CSpec.powArg zn (toCVal z) = CSpec.bind₂ Spec.atan2 z.im.toVal z.re.toVal := by
  unfold CSpec.powArg
  rw [ite_eq_right (fun hc => by
    have := (isZero_iff z).mpr hc.2
    rw [h] at this
    exact Bool.false_ne_true this)]
  rfl

/-- The base for the direction has the argument of `z`, up to the sign, and is `z` itself for a finite `z ≠ 0`. -/
theorem powDirBase_spec (zn : Bool) (z : AzComplexBigExpFloat) :
    (powDirBase zn z).1.isFinite = true ∧ toComplex (powDirBase zn z).1 ≠ 0 ∧
    (∀ t : ℝ, CSpec.powArg zn (toCVal z) = some (t : EReal) →
      t = (if (powDirBase zn z).2 then -1 else 1) * Complex.arg (toComplex (powDirBase zn z).1)) ∧
    (z.isFinite = true → z.isZero = false → (powDirBase zn z).1 = z ∧ (powDirBase zn z).2 = false) := by
  have arg1 : Complex.arg ⟨1, 0⟩ = 0 := Complex.arg_one
  have argn : Complex.arg ⟨-1, 0⟩ = Real.pi := by
    rw [show (⟨-1, 0⟩ : ℂ) = -1 from Complex.ext (by simp) (by simp)]; exact Complex.arg_neg_one
  have argi : Complex.arg ⟨0, 1⟩ = Real.pi / 2 := Complex.arg_I
  have argni : Complex.arg ⟨0, -1⟩ = -(Real.pi / 2) := by
    rw [show (⟨0, -1⟩ : ℂ) = -Complex.I from Complex.ext (by simp) (by simp)]; exact Complex.arg_neg_I
  obtain ⟨d1, d2, d3, d4⟩ := arg_diagonal
  have zf : fval AzBigExpFloat.zero = 0 := rfl
  -- a base with parts `x` and `±1`, or `±1` and `0`
  have mk1 : ∀ (x : AzBigExpFloat) (t : Bool), x.isFinite = true →
      (⟨x, unitOf t⟩ : AzComplexBigExpFloat).isFinite = true ∧ toComplex ⟨x, unitOf t⟩ ≠ 0 := fun x t hx =>
    ⟨(isFinite_iff _).mpr ⟨hx, (fval_unitOf t).1⟩, fun h => by
      have := congrArg Complex.im h
      rw [toComplex_im, (fval_unitOf t).2] at this
      cases t <;> norm_num at this⟩
  have mk2 : ∀ s : Bool, (⟨unitOf s, .zero⟩ : AzComplexBigExpFloat).isFinite = true ∧
      toComplex ⟨unitOf s, .zero⟩ ≠ 0 := fun s =>
    ⟨(isFinite_iff _).mpr ⟨(fval_unitOf s).1, rfl⟩, fun h => by
      have := congrArg Complex.re h
      rw [toComplex_re, (fval_unitOf s).2] at this
      cases s <;> norm_num at this⟩
  have nzr : ∀ (a : AzBigExpFloat) (t : Bool), (⟨a, .infinity t⟩ : AzComplexBigExpFloat).isZero = false :=
    fun a t => by simp [isZero]
  have nzl : ∀ (b : AzBigExpFloat) (t : Bool), (⟨.infinity t, b⟩ : AzComplexBigExpFloat).isZero = false :=
    fun a t => by simp [isZero]
  have tc : ∀ a b : AzBigExpFloat, toComplex ⟨a, b⟩ = ⟨fval a, fval b⟩ := fun _ _ => rfl
  obtain ⟨a, b⟩ := z
  -- an infinite imaginary part
  by_cases hb : ∃ t, b = .infinity t
  · obtain ⟨t, rfl⟩ := hb
    have nf : ¬ (⟨a, .infinity t⟩ : AzComplexBigExpFloat).isFinite = true := fun h =>
      absurd ((isFinite_iff _).mp h).2 (by simp [AzBigExpFloat.isFinite])
    rw [powArg_of_not_isZero zn (nzr a t)]
    unfold powDirBase
    cases a with
    | infinity s =>
      refine ⟨(mk1 _ t (fval_unitOf s).1).1, (mk1 _ t (fval_unitOf s).1).2, fun x hx => ?_, fun h => absurd h nf⟩
      rw [tc, (fval_unitOf s).2, (fval_unitOf t).2]
      cases s <;> cases t <;>
        simp only [toVal_infinity, CSpec.bind₂, Option.bind_some, Spec.atan2, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, EReal.coe_eq_coe_iff, bot_ne_top, d1, d2, d3, d4, one_mul]
          at hx ⊢ <;>
        exact hx.symm
    | nan => exact ⟨(mk1 _ t rfl).1, (mk1 _ t rfl).2, fun x hx => by simp [CSpec.bind₂] at hx, fun h => absurd h nf⟩
    | zero =>
      refine ⟨(mk1 _ t rfl).1, (mk1 _ t rfl).2, fun x hx => ?_, fun h => absurd h nf⟩
      rw [tc, zf, (fval_unitOf t).2]
      cases t <;>
        simp only [toVal_infinity, toVal_zero, CSpec.bind₂, Option.bind_some, Spec.atan2, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq, EReal.coe_eq_coe_iff, bot_ne_top, EReal.zero_ne_top,
          EReal.zero_ne_bot, argi, argni, one_mul] at hx ⊢ <;>
        exact hx.symm
    | finite s e q m hv =>
      refine ⟨(mk1 _ t rfl).1, (mk1 _ t rfl).2, fun x hx => ?_, fun h => absurd h nf⟩
      rw [tc, zf, (fval_unitOf t).2]
      cases t <;>
        simp only [toVal_infinity, toVal_finite, CSpec.bind₂, Option.bind_some, Spec.atan2, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq, EReal.coe_eq_coe_iff, bot_ne_top, EReal.coe_ne_top,
          EReal.coe_ne_bot, argi, argni, one_mul] at hx ⊢ <;>
        exact hx.symm
  -- an infinite real part
  by_cases ha : ∃ s, a = .infinity s
  · obtain ⟨s, rfl⟩ := ha
    have nf : ¬ (⟨.infinity s, b⟩ : AzComplexBigExpFloat).isFinite = true := fun h =>
      absurd ((isFinite_iff _).mp h).1 (by simp [AzBigExpFloat.isFinite])
    have e : powDirBase zn ⟨.infinity s, b⟩ = (⟨unitOf s, .zero⟩, !s && b.isNegative) := by
      unfold powDirBase
      cases b <;> first | rfl | exact absurd ⟨_, rfl⟩ hb
    rw [powArg_of_not_isZero zn (nzl b s), e]
    refine ⟨(mk2 s).1, (mk2 s).2, fun x hx => ?_, fun h => absurd h nf⟩
    dsimp only at hx ⊢
    rw [tc, (fval_unitOf s).2, zf]
    by_cases hbf : b.isFinite = true
    · have hbv := toVal_of_isFinite hbf
      have hsn := toVal_sign_of_isNegative hbv
      rw [hbv] at hx
      cases s
      · simp only [toVal_infinity, CSpec.bind₂, Option.bind_some, Bool.false_eq_true, ↓reduceIte] at hx
        cases hn : b.isNegative
        · rw [atan2_bot_of_nonneg (hsn.2 hn), Option.some.injEq, EReal.coe_eq_coe_iff] at hx
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, argn, one_mul]
          exact hx.symm
        · rw [atan2_bot_of_neg (hsn.1 hn), Option.some.injEq, EReal.coe_eq_coe_iff] at hx
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, argn, neg_mul, one_mul]
          exact hx.symm
      · simp only [toVal_infinity, CSpec.bind₂, Option.bind_some, Spec.atan2, ↓reduceIte,
          Option.some.injEq, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_eq_coe_iff] at hx
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, arg1, mul_zero]
        exact hx.symm
    · cases b with
      | nan => simp [CSpec.bind₂] at hx
      | infinity t => exact absurd ⟨t, rfl⟩ hb
      | zero => exact absurd rfl hbf
      | finite => exact absurd rfl hbf
  -- no infinite part
  have e : powDirBase zn ⟨a, b⟩ = if (⟨a, b⟩ : AzComplexBigExpFloat).isZero then (⟨unitOf !zn, .zero⟩, false)
      else if (⟨a, b⟩ : AzComplexBigExpFloat).isFinite then (⟨a, b⟩, false) else (one, false) := by
    unfold powDirBase
    cases b <;> first
      | exact absurd ⟨_, rfl⟩ hb
      | (cases a <;> first | exact absurd ⟨_, rfl⟩ ha | rfl)
  rw [e]
  by_cases h0 : (⟨a, b⟩ : AzComplexBigExpFloat).isZero = true
  · rw [ite_eq_left h0]
    refine ⟨(mk2 _).1, (mk2 _).2, fun x hx => ?_, fun _ h => absurd (h0.symm.trans h) (by simp)⟩
    dsimp only
    rw [tc, (fval_unitOf _).2, zf]
    unfold CSpec.powArg at hx
    rw [(isZero_iff _).mp h0] at hx
    cases zn
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, CVal.ofComplex, CSpec.bind₂, Option.bind_some,
        Spec.atan2_coe_coe, Option.some.injEq, EReal.coe_eq_coe_iff, Complex.zero_re, Complex.zero_im] at hx
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, arg1, mul_zero]
      rw [← hx]
      exact Complex.arg_zero
    · simp only [true_and, ↓reduceIte, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, argn, one_mul]
      exact hx.symm
  rw [ite_eq_right h0]
  have h0' : (⟨a, b⟩ : AzComplexBigExpFloat).isZero = false := by simpa using h0
  by_cases hf : (⟨a, b⟩ : AzComplexBigExpFloat).isFinite = true
  · rw [ite_eq_left hf]
    refine ⟨hf, fun h => h0 ((toComplex_eq_zero hf).mp h), fun x hx => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨h1, h2⟩ := (isFinite_iff _).mp hf
    rw [powArg_of_not_isZero zn h0', toVal_of_isFinite h1, toVal_of_isFinite h2] at hx
    simp only [CSpec.bind₂, Option.bind_some, Spec.atan2_coe_coe, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
    rw [ite_eq_right Bool.false_ne_true, one_mul, ← hx]
    rfl
  · rw [ite_eq_right hf]
    refine ⟨rfl, by rw [toComplex_one]; exact one_ne_zero, fun x hx => ?_, fun h => absurd h hf⟩
    exfalso
    rw [powArg_of_not_isZero zn h0'] at hx
    refine hf ((isFinite_iff _).mpr ⟨?_, ?_⟩)
    · cases a with
      | nan => cases h : b.toVal <;> simp [CSpec.bind₂, h] at hx
      | infinity s => exact absurd ⟨s, rfl⟩ ha
      | zero => rfl
      | finite => rfl
    · cases b with
      | nan => simp [CSpec.bind₂] at hx
      | infinity s => exact absurd ⟨s, rfl⟩ hb
      | zero => rfl
      | finite => rfl

/-! ### The direction -/

/-- **The direction.**  If the angle `φ` is finite, `powDirPart` is `ρ cos φ` or `ρ sin φ` for a `ρ > 0`, rounded. -/
theorem powDirPart_spec (zn sn : Bool) (z w : AzComplexBigExpFloat) {φ : ℝ}
    (hφ : CSpec.bind₂ Spec.add (CSpec.mulZ w.re.toVal (CSpec.powArg zn (toCVal z)))
      (CSpec.mulZ w.im.toVal (CSpec.lnAbs false (toCVal z))) = some (φ : EReal))
    (hθ : ∀ s, clsE (CSpec.powArg zn (toCVal z)) ≠ .inf s) :
    ∃ ρ : ℝ, 0 < ρ ∧ powDirPart zn sn z w = (roundVal 2 .Nearest (some ((ρ * cosSin sn φ : ℝ) : EReal))).1 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := add_fin (by rw [hφ]; exact sumClsE_coe φ)
  rw [hφ, Option.some.injEq, EReal.coe_eq_coe_iff] at hxy
  have hx' := mulZ_fin hx
  have hy' := mulZ_fin hy
  obtain ⟨b1, b2, b3, b4⟩ := powDirBase_spec zn z
  set b := powDirBase zn z with hbdef
  obtain ⟨u1, u2⟩ := finiteOrZero_spec w.re
  set V := if z.isFinite && !z.isZero then finiteOrZero w.im else .zero with hV
  have v1 : V.isFinite = true := by
    rw [hV]; split_ifs
    · exact (finiteOrZero_spec w.im).1
    · rfl
  -- the terms of the angle
  have hxe : x = (if b.2 then -1 else 1) * (fval (finiteOrZero w.re) * Complex.arg (toComplex b.1)) := by
    rw [hx', u2]
    cases hA : CSpec.powArg zn (toCVal z) with
    | none =>
      have : realOf w.re.toVal = 0 := by
        by_contra hc
        rw [hA] at hx
        have h1 : w.re.toVal ≠ some 0 := fun h => hc (by rw [h]; rfl)
        have : CSpec.mulZ w.re.toVal none = none := by
          unfold CSpec.mulZ
          rw [ite_eq_right (by simp [h1])]
          cases w.re.toVal <;> rfl
        rw [this] at hx
        exact absurd hx (by simp)
      rw [this]; simp
    | some A =>
      rw [hA] at hθ
      induction A with
      | top => exact absurd clsE_top (hθ true)
      | bot => exact absurd clsE_bot (hθ false)
      | coe t => rw [realOf_coe, b3 t hA]; ring
  have hye : y = (if b.2 then -1 else 1) * (fval V * Real.log ‖toComplex b.1‖) := by
    rw [hy', hV]
    by_cases hz : z.isFinite = true ∧ z.isZero = false
    · obtain ⟨e1, e2⟩ := b4 hz.1 hz.2
      rw [e1, e2, ite_eq_right Bool.false_ne_true, one_mul, ite_eq_left (by rw [hz.1, hz.2]; rfl),
        (finiteOrZero_spec w.im).2]
      congr 1
      have hc : toComplex z ≠ 0 := fun h => by
        have := (toComplex_eq_zero hz.1).mp h
        rw [hz.2] at this
        exact Bool.false_ne_true this
      have := congrArg Prod.fst (ln_ofComplex hc)
      rw [toCVal_of_isFinite hz.1]
      unfold CSpec.ln at this
      dsimp only at this
      rw [this, ← Complex.log_re]
      rfl
    · rw [ite_eq_right (c := (z.isFinite && !z.isZero) = true) (by simpa using hz)]
      have : realOf (CSpec.lnAbs false (toCVal z)) = 0 := by
        unfold CSpec.lnAbs
        split_ifs with h1 h2
        · rfl
        · have hf := (isFin_toCVal z).mp h2
          have h0 : z.isZero = true := by
            by_contra hc
            exact hz ⟨hf, by simpa using hc⟩
          rw [toCVal_of_isFinite hf, CSpec.val_ofComplex, (toComplex_eq_zero hf).mpr h0]
          simp [CSpec.halfLog, lnS, realOf]
        · rfl
      rw [this, show fval AzBigExpFloat.zero = 0 from rfl]; ring
  have hwf : (⟨finiteOrZero w.re, V⟩ : AzComplexBigExpFloat).isFinite = true := (isFinite_iff _).mpr ⟨u1, v1⟩
  have key : ∀ sn, partOf sn (toComplex b.1 ^ toComplex ⟨finiteOrZero w.re, V⟩) = _ := fun sn =>
    partOf_cpow sn b2 (fval (finiteOrZero w.re)) (fval V)
  refine ⟨_, Real.exp_pos (fval (finiteOrZero w.re) * Real.log ‖toComplex b.1‖
    - fval V * Complex.arg (toComplex b.1)), ?_⟩
  unfold powDirPart
  dsimp only
  rw [← hbdef, ← hV, powFinitePart_eq sn b1 b2 hwf, key]
  rw [hxy, hxe, hye]
  generalize fval (finiteOrZero w.re) * Complex.arg (toComplex b.1) = X
  generalize fval V * Real.log ‖toComplex b.1‖ = Y
  generalize Real.exp _ = ρ
  cases b.2
  · simp
  · cases sn
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, cosSin]
      rw [← neg_add, Real.cos_neg]
    · simp only [Bool.and_self, ↓reduceIte, neg_mul, one_mul, cosSin]
      rw [← neg_add, Real.sin_neg, mul_neg, roundVal_neg]
      rfl

end Azurite.AzComplexBigExpFloat
