/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.RatData
public import Azurite.AzBigExpFloat.Equiv.AgmBracket
public import Azurite.AzRat.Equiv.LogBase2

@[expose] public section

/-!
# Equivalence: from the rational data of a result to real numbers

For `ratData r = some (s, n, d)` (typically proven by `decide +kernel`):

* `toVal_of_ratData`: the float of `r` has the value `ratDataVal s n d`, that is `n / d`
  (`ratDataVal_true`) or `−(n / d)` (`ratDataVal_false`);
* **`ratData_floor_le`**: if `r = roundVal p .Floor (some v)` then `ratDataVal s n d ≤ v`;
* **`le_ratData_ceiling`**: if `r = roundVal p .Ceiling (some v)` then `v ≤ ratDataVal s n d`.

The hypothesis `r = roundVal p mode (some v)` is the specification of a correctly rounded
function at a real value, e.g. `piPrecRound_eq_liftVal₀ p .Floor` (`liftVal₀ x p mode` is
`roundVal p mode x` by definition).
-/

namespace Azurite.AzBigExpFloat

/-- The real number with the data `(s, n, d)`: `n / d` or `−(n / d)`. -/
noncomputable def ratDataVal (s : Bool) (n d : ℕ) : ℝ :=
  if s then (n : ℝ) / d else -((n : ℝ) / d)

@[simp] theorem ratDataVal_true (n d : ℕ) : ratDataVal true n d = (n : ℝ) / d := rfl

@[simp] theorem ratDataVal_false (n d : ℕ) : ratDataVal false n d = -((n : ℝ) / d) := rfl

/-- **The value of a float with given rational data.** -/
theorem toVal_of_ratData {r : AzBigExpFloat × Ordering} {s : Bool} {n d : ℕ}
    (h : ratData r = some (s, n, d)) :
    r.1.toVal = some ((ratDataVal s n d : ℝ) : EReal) := by
  unfold ratData at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨q, hq, hqd⟩ := h
  simp only [Prod.mk.injEq] at hqd
  obtain ⟨hs, hn, hd⟩ := hqd
  rw [toVal_of_toAzRat? _ _ hq, AzRat.toRat_cast_eq, hs, hn, hd]
  cases s <;> simp [ratDataVal, neg_div]

/-- **A lower bound from a result rounded down.** -/
theorem ratData_floor_le {p : ℕ} [NeZero p] {v : ℝ} {r : AzBigExpFloat × Ordering} {s : Bool}
    {n d : ℕ} (hr : r = roundVal p .Floor (some (v : EReal)))
    (h : ratData r = some (s, n, d)) : ratDataVal s n d ≤ v := by
  obtain ⟨v', hv', hle, -⟩ := roundVal_floor_spec p v
  have hval := toVal_of_ratData h
  rw [hr, hv', Option.some.injEq, EReal.coe_eq_coe_iff] at hval
  rw [← hval]
  exact hle

/-- **An upper bound from a result rounded up.** -/
theorem le_ratData_ceiling {p : ℕ} [NeZero p] {v : ℝ} {r : AzBigExpFloat × Ordering} {s : Bool}
    {n d : ℕ} (hr : r = roundVal p .Ceiling (some (v : EReal)))
    (h : ratData r = some (s, n, d)) : v ≤ ratDataVal s n d := by
  obtain ⟨v', hv', hle⟩ := roundVal_ceiling_spec p v
  have hval := toVal_of_ratData h
  rw [hr, hv', Option.some.injEq, EReal.coe_eq_coe_iff] at hval
  rw [← hval]
  exact hle

end Azurite.AzBigExpFloat
