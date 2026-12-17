/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.Interval

@[expose] public section

/-!
# Checking printed decimals against an enclosure

`enclIn b a c k` decides, from the exact rational values of the endpoints of an enclosure `b`,
that `a/10^k < lo` and `hi < c/10^k`; `enclIn_spec` turns a `true` (proved by `decide +kernel`)
into `a/10^k < x < c/10^k` for every `x` enclosed by `b`. This keeps the long endpoint rationals
out of the statements.
-/

namespace Azurite.AzBigExpFloat

/-- `a/10^k <` the value with data `(s, n, d)`. -/
def gtData : Option (Bool × Nat × Nat) → Int → Nat → Bool
  | some (s, n, d), a, k => decide (0 < d) && decide (a * d < (if s then (n : Int) else -n) * 10 ^ k)
  | none, _, _ => false

/-- The value with data `(s, n, d)` `< c/10^k`. -/
def ltData : Option (Bool × Nat × Nat) → Int → Nat → Bool
  | some (s, n, d), c, k => decide (0 < d) && decide ((if s then (n : Int) else -n) * 10 ^ k < c * d)
  | none, _, _ => false

/-- The enclosure lies strictly inside `(a/10^k, c/10^k)`. -/
def enclIn (b : Encl) (a c : Int) (k : Nat) : Bool :=
  gtData (valData b.1) a k && ltData (valData b.2) c k

theorem signedVal_eq_int (s : Bool) (n d : ℕ) :
    signedVal s n d = (((if s then (n : ℤ) else -n : ℤ) : ℝ)) / d := by
  unfold signedVal; split_ifs <;> push_cast <;> rfl

theorem gtData_spec {x : AzBigExpFloat} {v : ℝ} (hx : x.toVal = some (v : EReal)) {a : ℤ} {k : ℕ}
    (h : gtData (valData x) a k = true) : (a : ℝ) / 10 ^ k < v := by
  match e : valData x with
  | some (s, n, d) =>
    rw [e] at h
    simp only [gtData, Bool.and_eq_true, decide_eq_true_eq] at h
    have hv := toVal_of_valData e
    rw [hx, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
    rw [hv, signedVal_eq_int, div_lt_div_iff₀ (by positivity) (by exact_mod_cast h.1)]
    exact_mod_cast h.2
  | none => rw [e] at h; simp [gtData] at h

theorem ltData_spec {x : AzBigExpFloat} {v : ℝ} (hx : x.toVal = some (v : EReal)) {c : ℤ} {k : ℕ}
    (h : ltData (valData x) c k = true) : v < (c : ℝ) / 10 ^ k := by
  match e : valData x with
  | some (s, n, d) =>
    rw [e] at h
    simp only [ltData, Bool.and_eq_true, decide_eq_true_eq] at h
    have hv := toVal_of_valData e
    rw [hx, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
    rw [hv, signedVal_eq_int, div_lt_div_iff₀ (by exact_mod_cast h.1) (by positivity)]
    exact_mod_cast h.2
  | none => rw [e] at h; simp [ltData] at h

theorem enclIn_spec {b : Encl} {x : ℝ} (hb : IsEncl b x) {a c : ℤ} {k : ℕ}
    (h : enclIn b a c k = true) : (a : ℝ) / 10 ^ k < x ∧ x < (c : ℝ) / 10 ^ k := by
  unfold enclIn at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hk : (0 : ℝ) < 10 ^ k := by positivity
  match e1 : valData b.1, e2 : valData b.2 with
  | some (s₁, n₁, d₁), some (s₂, n₂, d₂) =>
    rw [e1] at h1
    rw [e2] at h2
    simp only [gtData, ltData, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    obtain ⟨l, u⟩ := hb.bounds e1 e2
    rw [signedVal_eq_int] at l u
    have hd1 : (0 : ℝ) < d₁ := by exact_mod_cast h1.1
    have hd2 : (0 : ℝ) < d₂ := by exact_mod_cast h2.1
    constructor
    · refine lt_of_lt_of_le ?_ l
      rw [div_lt_div_iff₀ hk hd1]
      exact_mod_cast h1.2
    · refine lt_of_le_of_lt u ?_
      rw [div_lt_div_iff₀ hd2 hk]
      exact_mod_cast h2.2
  | none, _ => rw [e1] at h1; simp [gtData] at h1
  | some _, none => rw [e2] at h2; simp [ltData] at h2

end Azurite.AzBigExpFloat
