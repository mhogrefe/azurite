/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The parameter inequalities of the stage induction

All sizes are bounded by powers of two.  With `q = 2^(g+1)`, `T = 2^(2g)`, a stage `e ≥ 2g`
(the function vanishes to order `2^e`, the derivatives of order `< 2^(e+1)` are estimated),
`m = l + e + 2` and `J = 4m`:

* `star_holds`: for `g = 4l + 40`, `2^(2l+2)·36·m²·2^g ≤ 2^e` for every `e ≥ 2g`;
* `expo_lt`: the sum of the exponents of the upper bounds is below `2^e(8m + 1)`, the exponent
  of the Schwarz gain;
* `pure_ineq`: the resulting inequality between real numbers.
-/

namespace Azurite.Schneider

theorem two_mul_add_four_le (e : ℕ) (he : 4 ≤ e) : 2 * e + 4 ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih => rw [pow_succ]; omega

/-- The threshold for `g`. -/
theorem star_holds (l : ℕ) (e : ℕ) (he : 2 * (4 * l + 40) ≤ e) :
    2 ^ (2 * l + 2) * 36 * (l + e + 2) ^ 2 * 2 ^ (4 * l + 40) ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base =>
    have h1 : l < 2 ^ l := Nat.lt_two_pow_self
    have h2 : l + 2 * (4 * l + 40) + 2 ≤ 2 ^ (l + 7) := by
      rw [pow_add]
      omega
    have h3 : (l + 2 * (4 * l + 40) + 2) ^ 2 ≤ 2 ^ (2 * l + 14) := by
      calc (l + 2 * (4 * l + 40) + 2) ^ 2 ≤ (2 ^ (l + 7)) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 2 ^ (2 * l + 14) := by rw [← pow_mul]; congr 1; ring
    calc 2 ^ (2 * l + 2) * 36 * (l + 2 * (4 * l + 40) + 2) ^ 2 * 2 ^ (4 * l + 40)
        ≤ 2 ^ (2 * l + 2) * 2 ^ 6 * 2 ^ (2 * l + 14) * 2 ^ (4 * l + 40) := by
          gcongr
          norm_num
      _ = 2 ^ (8 * l + 62) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (2 * (4 * l + 40)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  | succ e he ih =>
    have hm : (l + (e + 1) + 2) ^ 2 ≤ 2 * (l + e + 2) ^ 2 := by
      have : 3 ≤ l + e + 2 := by omega
      nlinarith
    calc 2 ^ (2 * l + 2) * 36 * (l + (e + 1) + 2) ^ 2 * 2 ^ (4 * l + 40)
        ≤ 2 ^ (2 * l + 2) * 36 * (2 * (l + e + 2) ^ 2) * 2 ^ (4 * l + 40) := by gcongr
      _ = 2 * (2 ^ (2 * l + 2) * 36 * (l + e + 2) ^ 2 * 2 ^ (4 * l + 40)) := by ring
      _ ≤ 2 * 2 ^ e := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (e + 1) := by rw [pow_succ]; ring

/-- **The exponents.** -/
theorem expo_lt {l g e m q : ℕ} (hq : q = 2 ^ (g + 1)) (hm : m = l + e + 2) (hg : 2 ≤ g)
    (he : 2 * g ≤ e) (hstar : 2 ^ (2 * l + 2) * 36 * m ^ 2 * 2 ^ g ≤ 2 ^ e) :
    (e + 1) * 2 ^ (e + 1) + l * 2 ^ (e + 1) + 2 * m * (2 ^ (2 * l) * (4 * m + 1) ^ 2 * (2 * q))
      + (2 * g + 2) + ((2 * g + 2) + (l + 2 * g + 1) * 2 ^ (2 * g) + l * 2 ^ (2 * g + 1))
      + l * q + l * (4 * m + 1) * q < 2 ^ e * (8 * m + 1) := by
  set P := 2 ^ e with hP
  set G := 2 ^ g with hG
  set Lam := 2 ^ (2 * l) with hLam
  have hP1 : 2 ^ (e + 1) = 2 * P := by rw [pow_succ]; ring
  have hq' : q = 2 * G := by rw [hq, pow_succ]; ring
  have hG2 : 2 ^ (2 * g) = G * G := by rw [two_mul, pow_add]
  have hG21 : 2 ^ (2 * g + 1) = 2 * (G * G) := by rw [pow_succ, hG2]; ring
  have hL2 : 2 ^ (2 * l + 2) = 4 * Lam := by rw [pow_add]; ring
  have hGP : G * G ≤ P := by
    rw [← hG2]
    exact Nat.pow_le_pow_right (by norm_num) he
  have hLam1 : 1 ≤ Lam := Nat.one_le_two_pow
  have hG1 : 1 ≤ G := Nat.one_le_two_pow
  have hP0 : 0 < P := Nat.two_pow_pos e
  rw [hL2] at hstar
  rw [hP1, hq', hG2, hG21]
  have hm1 : 1 ≤ m := by omega
  have hlm : l ≤ m := by omega
  -- the pole and exponential terms
  have h25 : 2 * m * (Lam * (4 * m + 1) ^ 2 * (2 * (2 * G))) + l * (2 * G)
      + l * (4 * m + 1) * (2 * G) ≤ 2 * m * P := by
    have ha : 2 * m * (Lam * (4 * m + 1) ^ 2 * (2 * (2 * G))) + l * (2 * G)
        + l * (4 * m + 1) * (2 * G) ≤ 8 * G * Lam * m * (4 * m + 2) ^ 2 := by
      have h1 : l * (2 * G) + l * (4 * m + 1) * (2 * G) ≤ 8 * G * Lam * m * (8 * m + 3) := by
        calc l * (2 * G) + l * (4 * m + 1) * (2 * G) = 2 * G * (l * (4 * m + 2)) := by ring
          _ ≤ 2 * G * (m * (8 * m + 3)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hlm (by omega))
          _ ≤ 2 * G * (4 * Lam * (m * (8 * m + 3))) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
          _ = 8 * G * Lam * m * (8 * m + 3) := by ring
      calc 2 * m * (Lam * (4 * m + 1) ^ 2 * (2 * (2 * G))) + l * (2 * G)
            + l * (4 * m + 1) * (2 * G)
          ≤ 8 * G * Lam * m * (4 * m + 1) ^ 2 + 8 * G * Lam * m * (8 * m + 3) := by
            have e1 : 2 * m * (Lam * (4 * m + 1) ^ 2 * (2 * (2 * G)))
                = 8 * G * Lam * m * (4 * m + 1) ^ 2 := by ring
            omega
        _ = 8 * G * Lam * m * (4 * m + 2) ^ 2 := by ring
    have hb : 8 * G * Lam * m * (4 * m + 2) ^ 2 ≤ 8 * G * Lam * m * (36 * m ^ 2) := by
      gcongr
      nlinarith
    have hc : 8 * G * Lam * m * (36 * m ^ 2) = 2 * m * (4 * Lam * 36 * m ^ 2 * G) := by ring
    rw [hc] at hb
    exact ha.trans (hb.trans (Nat.mul_le_mul_left _ hstar))
  have h4 : (l + 2 * g + 1) * (G * G) + l * (2 * (G * G)) ≤ 3 * m * P := by
    calc (l + 2 * g + 1) * (G * G) + l * (2 * (G * G)) = (3 * l + 2 * g + 1) * (G * G) := by ring
      _ ≤ 3 * m * P := Nat.mul_le_mul (by omega) hGP
  have h3 : 2 * g + 2 + (2 * g + 2) ≤ P := by
    have := two_mul_add_four_le e (by omega)
    omega
  have h1 : (e + 1) * (2 * P) + l * (2 * P) = 2 * P * (l + e + 1) := by ring
  have hfin : 2 * P * (l + e + 1) + 2 * m * P + 3 * m * P + P < P * (8 * m + 1) := by
    rw [hm]
    nlinarith
  linarith

/-- **The inequality between the real bounds.** -/
theorem pure_ineq {nf c1n Xp qq Hh Yq Wq : ℝ} {x1 x2 x3 x4 x5 x6 x7 Z : ℕ}
    (h1 : nf ≤ 2 ^ x1) (h2 : c1n ≤ 2 ^ x2) (h3 : Xp ≤ 2 ^ x3) (h4 : qq ≤ 2 ^ x4)
    (h5 : Hh ≤ 2 ^ x5) (h6 : Yq ≤ 2 ^ x6) (h7 : Wq ≤ 2 ^ x7)
    (n2 : 0 ≤ c1n) (n3 : 0 ≤ Xp) (n4 : 0 ≤ qq) (n5 : 0 ≤ Hh) (n6 : 0 ≤ Yq)
    (n7 : 0 ≤ Wq) (hZ : x1 + x2 + x3 + x4 + x5 + x6 + x7 < Z) :
    nf * c1n * ((1 / 2) ^ Z * (Xp * (qq * (Hh * Yq * Wq)))) < 1 := by
  have hprod : nf * c1n * (Xp * (qq * (Hh * Yq * Wq)))
      ≤ 2 ^ x1 * 2 ^ x2 * (2 ^ x3 * (2 ^ x4 * (2 ^ x5 * 2 ^ x6 * 2 ^ x7))) := by
    gcongr
  have hpow : (2 : ℝ) ^ x1 * 2 ^ x2 * (2 ^ x3 * (2 ^ x4 * (2 ^ x5 * 2 ^ x6 * 2 ^ x7)))
      = 2 ^ (x1 + x2 + x3 + x4 + x5 + x6 + x7) := by
    simp only [pow_add]
    ring
  have hlt : (2 : ℝ) ^ (x1 + x2 + x3 + x4 + x5 + x6 + x7) < 2 ^ Z :=
    pow_lt_pow_right₀ one_lt_two hZ
  have hZpos : (0 : ℝ) < 2 ^ Z := by positivity
  have e : nf * c1n * ((1 / 2) ^ Z * (Xp * (qq * (Hh * Yq * Wq))))
      = nf * c1n * (Xp * (qq * (Hh * Yq * Wq))) / 2 ^ Z := by
    rw [one_div, inv_pow]
    field_simp
  rw [e, div_lt_one hZpos]
  linarith

end Azurite.Schneider
