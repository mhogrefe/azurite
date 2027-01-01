/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Dot
public import Azurite.AzBigExpFloat.Equiv.Sum
public import Azurite.AzBigExpFloat.Equiv.SumQuot
public import Azurite.AzBigExpFloat.Equiv.AddMul

@[expose] public section

/-!
## Correct rounding of dot products

`dotPrecRound_eq`: for all lists the result is the correct rounding of `Spec.dot`, the sum of the products by `Spec.mul` and `Spec.add`; for finite floats this is the real dot
product (`dotPrecRound_eq_of_finite`).  `toVal_dotFloat64` and `toVal_dotFloat32` are the same for primitive floats.
-/

namespace Azurite.AzBigExpFloat

namespace Spec

/-- The dot product of two lists of values that may be undefined. -/
noncomputable def dot (as bs : List (Option EReal)) : Option EReal :=
  (List.zipWith (fun a b => a.bind fun a => b.bind fun b => mul a b) as bs).foldr (fun x acc => x.bind fun a => acc.bind fun b => add a b) (some 0)

end Spec

theorem spec_sum_zipWith_exactMul (xs ys : List AzBigExpFloat) : Spec.sum (List.zipWith exactMul xs ys) = Spec.dot (xs.map toVal) (ys.map toVal) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have e : Spec.sum (List.zipWith exactMul (x :: xs) (y :: ys))
          = (exactMul x y).toVal.bind fun a => (Spec.sum (List.zipWith exactMul xs ys)).bind fun b => Spec.add a b := rfl
      rw [e, ih, toVal_exactMul]
      rfl

/-- **The dot product is correctly rounded**, for all lists. -/
theorem dotPrecRound_eq (xs ys : List AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    dotPrecRound xs ys p mode = roundVal p mode (Spec.dot (xs.map toVal) (ys.map toVal)) := by
  rw [dotPrecRound, sumPrecRound_eq, spec_sum_zipWith_exactMul]

/-- **The dot product of finite floats is correctly rounded.** -/
theorem dotPrecRound_eq_of_finite {xs ys : List AzBigExpFloat} (hx : AllFinite xs) (hy : AllFinite ys) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    dotPrecRound xs ys p mode = roundVal p mode (some (((List.zipWith (fun x y => fval x * fval y) xs ys).sum : ℝ) : EReal)) := by
  have key : AllFinite (List.zipWith exactMul xs ys) ∧ realSum (List.zipWith exactMul xs ys) = (List.zipWith (fun x y => fval x * fval y) xs ys).sum := by
    induction xs generalizing ys with
    | nil => exact ⟨fun z hz => by simp at hz, by simp⟩
    | cons x xs ih =>
      cases ys with
      | nil => exact ⟨fun z hz => by simp at hz, by simp⟩
      | cons y ys =>
        obtain ⟨h1, h2⟩ := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        have h : (exactMul x y).toVal = some ((fval x * fval y : ℝ) : EReal) := by
          rw [toVal_exactMul, toVal_of_isFinite (hx x List.mem_cons_self), toVal_of_isFinite (hy y List.mem_cons_self), Option.bind_some, Option.bind_some,
            Spec.mul_coe_coe]
        refine ⟨fun z hz => ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact isFinite_of_toVal_coe h
          · exact h1 z hz
        · rw [List.zipWith_cons_cons, realSum_cons, h2, fval_of_toVal_coe h, List.zipWith_cons_cons, List.sum_cons]
  rw [dotPrecRound, sumPrecRound_eq, spec_sum_of_finite key.1, key.2]

/-! ### Through `Float` -/

/-- `dotFloat64` is the binary64 rounding of the exact dot product of the values. -/
theorem toVal_dotFloat64 (xs ys : List Float) : (dotFloat64 xs ys).toModel.unpack.toVal
    = roundBinary64Val (Spec.dot (xs.map fun x => x.toModel.unpack.toVal) (ys.map fun x => x.toModel.unpack.toVal)) := by
  unfold dotFloat64
  dsimp only
  rw [toVal_emulateFinishZ, dotPrecRound_eq, toVal_emulateFinish_roundVal, List.map_map, List.map_map]
  simp only [Function.comp_def, toVal_ofFloat64]

/-- `dotFloat32` is the binary32 rounding of the exact dot product of the values. -/
theorem toVal_dotFloat32 (xs ys : List Float32) : (dotFloat32 xs ys).toModel.unpack.toVal
    = roundBinary32Val (Spec.dot (xs.map fun x => x.toModel.unpack.toVal) (ys.map fun x => x.toModel.unpack.toVal)) := by
  unfold dotFloat32
  dsimp only
  rw [toVal_emulateFinishZ32, dotPrecRound_eq, toVal_emulateFinish32_roundVal, List.map_map, List.map_map]
  simp only [Function.comp_def, toVal_ofFloat32]

end Azurite.AzBigExpFloat
